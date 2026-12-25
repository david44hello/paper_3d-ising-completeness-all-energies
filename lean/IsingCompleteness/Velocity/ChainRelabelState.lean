-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainRelabelRead

/-!
# The operator of a relabelling symbol is the product map on the evolution of particle states

The theorems of `OutCore.lean` for a map `β : Fin n → κ` of the factors. The condition on the symbol is stated for its values on all configurations near the velocities that occur.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace Pointwise
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

section core
variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- The component of a family with one component. -/
noncomputable def valB : T.Fam (Idx.single κ) →L[ℂ] T.HH κ := evF (I := Idx.single κ) ()

lemma norm_valB_le (f : T.Fam (Idx.single κ)) : ‖valB f‖ ≤ ‖f‖ := norm_apply_le (I := Idx.single κ) () f

/-- The operator of the symbol, as an operator into the row space. -/
noncomputable def symOpB {P : CalcParam} (𝒞 : Calculus Em P) (F : Sym (Idx.single (Fin n)) (Idx.single κ)) (t : ℝ) : T.HH (Fin n) →L[ℂ] S.KK ω κ :=
  (Em.emb κ).toContinuousLinearMap.comp (valB.comp ((𝒞.op t (wide P t _) (F.scaled t)).comp oneFamL))

lemma symOpB_apply {P : CalcParam} (𝒞 : Calculus Em P) (F : Sym (Idx.single (Fin n)) (Idx.single κ)) (t : ℝ) (v : T.HH (Fin n)) :
    symOpB 𝒞 F t v = Em.emb κ (valB (𝒞.op t (wide P t _) (F.scaled t) (oneFam v))) := rfl

/-- The operators are bounded, uniformly in the time. -/
lemma symOpB_bound {P : CalcParam} (𝒞 : Calculus Em P) {M : ℕ → ℝ} {F : Sym (Idx.single (Fin n)) (Idx.single κ)} (hF : ∀ t ≥ 1, IsSym P M t 1 (F.scaled t)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℝ in atTop, ∀ v, ‖symOpB 𝒞 F t v‖ ≤ B * ‖v‖ := by
  obtain ⟨C₁, L₁, h1⟩ := 𝒞.norm_le M
  obtain ⟨L₂, h2⟩ := Tame.of_ball P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨|M 0| + |C₁|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop L₁, eventually_ge_atTop L₂, eventually_ge_atTop 1, out_wide_cell P (Idx.single (Fin n))] with t a1 a2 a3 a4 v
  have hS := hF t a3
  have h3 := h1 t a1 _ _ _ 1 _ _ hS a4.1 (h2 t a2 _ _ _ _ a4.2) hS.supLE
  have h5 : t ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos a3 (by linarith [P.δ_pos])
  have h6 : 0 ≤ t ^ (-(P.δ / 4)) := by positivity
  rw [symOpB_apply, LinearIsometry.norm_map]
  refine (norm_valB_le _).trans ((ContinuousLinearMap.le_of_opNorm_le _ h3 _).trans ?_)
  rw [norm_oneFam]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_one, mul_one]
  nlinarith [le_abs_self C₁, abs_nonneg C₁]

set_option maxHeartbeats 1000000 in
/-- **On states in small balls about `t v_i` the operator is the product map.** -/
theorem relabel_state {β : Fin n → κ} (hβ : Function.Surjective β) (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {P : CalcParam} (hm : P.m = T.m) {M : ℕ → ℝ} {F : Sym (Idx.single (Fin n)) (Idx.single κ)}
    (hF : ∀ t ≥ 1, IsSym P M t 1 (F.scaled t)) {D W : Fin n → Set (ℝ × ℝ)} (hb : ∀ i, Bornology.IsBounded (D i)) {d : ℝ} (hd0 : 0 < d) (hd : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, d ≤ dist x y)
    {ρ : ℝ} (hρ : 0 < ρ) (hWD : ∀ i, W i ⊆ D i)
    (hval : ∀ (k : ℕ) (o : Fin k → Fin n) (u : Fin k → κ) (l : Fin k → Pt), Room P.m P.Y (1 / 6) l → (∀ c, ∃ w ∈ W (o c), dist (toPlane (l c).2.2) w ≤ ρ) → F () () k o u l = if u = β ∘ o ∧ Function.Surjective o then 1 else 0)
    {y : Fin n → ℝ} (hy : ∑ i, y i ≤ P.Y) (hcard : (n : ℝ) * P.m ≤ 2 * P.Y) {x : Fin n → T.H} (hx : ∀ i, Strong Em (y i) (x i)) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℝ in atTop, ∀ b : Fin n → Graf.V2, (∀ i, ((b i 0, b i 1) : ℝ × ℝ) ∈ t • W i) →
      ‖symOpB (𝒦 P hm) F t (HT.tp fun i => T.U (sp (b i)) (x i)) - S.Kread ω β (timeReg D d t) (Em.emb (Fin n) (HT.tp fun i => T.U (sp (b i)) (x i)))‖ ≤ B * (t ^ N)⁻¹ ∧
        ‖Em.emb (Fin n) (HT.tp fun i => T.U (sp (b i)) (x i)) - S.KE ω (timeReg D d t) (Em.emb (Fin n) (HT.tp fun i => T.U (sp (b i)) (x i)))‖ ≤ B * (t ^ N)⁻¹ := by
  classical
  obtain ⟨R, hR0, hR⟩ := exists_bound_all hb
  set e := min (d / 8) (ρ / 2) with he
  have he0 : 0 < e := by positivity
  have hed : e ≤ d / 8 := min_le_left _ _
  have heρ : e ≤ ρ / 2 := min_le_right _ _
  set P' := finer P e he0 with hP'
  have hm' : P'.m = T.m := hm
  set 𝒞 := 𝒦 P hm with h𝒞
  set 𝒞' := 𝒦 P' hm' with h𝒞'
  have hr0 := 𝒞'.r₀_pos
  have hr1 : 𝒞'.r₀ ≤ P.ε₀ / 8 := 𝒞'.r₀_small.trans (min_le_left _ _)
  have hr2 : 𝒞'.r₀ ≤ e / 4 := 𝒞'.r₀_small.trans (min_le_right _ _)
  have hP'2 : P'.ε₂ ≤ e := min_le_right _ _
  obtain ⟨q, hq0, hst⟩ := strong_states_tp Em hIn.lattice hω hx
  obtain ⟨C₁, L₁, h1⟩ := 𝒞.region M 1 one_pos N
  obtain ⟨C₂, L₂, h2⟩ := h𝒦 P P' hm hm' M 1 one_pos N
  obtain ⟨C₃, L₃, h3⟩ := 𝒞'.relabel M 1 one_pos N
  obtain ⟨L₄, h4⟩ := Tame.of_ball P 𝒞.r₀ 𝒞.r₀_pos.le
  obtain ⟨L₅, h5⟩ := Tame.of_ball P P.ε₀ P.ε₀_pos.le
  obtain ⟨L₆, h6⟩ := Tame.of_ball P' P'.ε₀ P'.ε₀_pos.le
  have hε₀ := P.ε₀_pos
  refine ⟨(|C₁| + |C₂| + 2 * |C₃| + 2) * q, by positivity, ?_⟩
  filter_upwards [hst, eventually_ge_atTop (max (max L₁ L₂) (max L₃ (max L₄ (max L₅ L₆)))), eventually_ge_atTop 1, out_wide_cell P (Idx.single (Fin n)), read_lateB (T := T) β hIn.lattice hω hb hd0 hd,
    sqrt_small (κ := min (P.ε₀ / 8) (e / 4)) (by positivity), linear_small P.δ P.δ_pos (R + 1), exp_small N] with t a1 a2 a3 a4 a5 a6 a7 a8 b hbW
  have b1 : L₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans a2
  have b2 : L₂ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans a2
  have b3 : L₃ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans a2
  have b4 : L₄ ≤ t := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans a2
  have b5 : L₅ ≤ t := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans a2
  have b6 : L₆ ≤ t := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans a2
  have ht0 : 0 < t := one_pos.trans_le a3
  have hhalf0 : 0 ≤ t ^ (1 / 2 : ℝ) := by positivity
  have c1 : t ^ (1 / 2 : ℝ) ≤ P.ε₀ / 8 * t := a6.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le)
  have c2 : t ^ (1 / 2 : ℝ) ≤ e / 4 * t := a6.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht0.le)
  have c3 : 𝒞'.r₀ * t ≤ P.ε₀ / 8 * t := mul_le_mul_of_nonneg_right hr1 ht0.le
  have c4 : 𝒞'.r₀ * t ≤ e / 4 * t := mul_le_mul_of_nonneg_right hr2 ht0.le
  have c5 : e * t ≤ d / 8 * t := mul_le_mul_of_nonneg_right hed ht0.le
  have c6 : e * t ≤ ρ / 2 * t := mul_le_mul_of_nonneg_right heρ ht0.le
  obtain ⟨s1, s2, s3, s4⟩ := a1 b
  set v : T.HH (Fin n) := HT.tp fun i => T.U (sp (b i)) (x i) with hv
  set u : S.KK ω (Fin n) := Em.emb (Fin n) v with hu
  set z : Fin n → Plane := fun i => (b i 0, b i 1) with hz
  set A : Set (Fin n × Plane) := balls z fun _ => t ^ (1 / 2 : ℝ) with hA
  set vf : T.Fam (Idx.single (Fin n)) := oneFam v with hvf
  have hvu : ‖v‖ ≤ q := s3
  have hstate : IsState Em 1 t (∑ i, y i) q (I := Idx.single (Fin n)) (fun _ => A) vf := isState_single Em s1 s2 s3 s4
  have hzt : ∀ i, (i, z i) ∈ farReg D t := fun i => Set.smul_set_mono (hWD i) (hbW i)
  have hzn : ∀ i, dist (z i) 0 ≤ R * t := fun i => by
    obtain ⟨w, hw, hwz⟩ := hbW i
    have hwz' : t • w = z i := hwz
    rw [← hwz', dist_zero_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hR i w (hWD i hw)) ht0.le
  have h12 : t ^ (1 / 2 : ℝ) ≤ t := by
    calc t ^ (1 / 2 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le a3 (by norm_num)
      _ = t := Real.rpow_one t
  have hAw : A ⊆ wide P t (Idx.single (Fin n)) () := fun p hp => by
    have d1 : dist p.2 (z p.1) ≤ t ^ (1 / 2 : ℝ) := hp
    change dist p.2 0 ≤ 4 * t ^ (1 + P.δ)
    exact (dist_triangle _ (z p.1) _).trans (by linarith [hzn p.1])
  have hAball : A ⊆ {p | dist p.2 0 ≤ Real.exp (2 * t ^ (1 / 100 : ℝ))} := hAw.trans (a4.2 ())
  have hAcell : IsCell (I := Idx.single (Fin n)) t (fun _ => A) := fun _ => ⟨fun _ => 0, hAball⟩
  have hwstate : IsState Em 1 t (∑ i, y i) q (wide P t (Idx.single (Fin n))) vf := hstate.widen (fun _ => hAw) ((norm_oneFam v).le.trans hvu) le_rfl
  have hS := hF t a3
  have hS' : IsSym P' M t 1 (F.scaled t) := isSym_finer he0 hS
  -- the four steps
  have k1 := h1 t b1 _ _ (F.scaled t) 1 (fun _ => A) (wide P t _) vf (∑ i, y i) q hS hAcell a4.1 (h4 t b4 _ _ _ _ fun _ => hAball) (h4 t b4 _ _ _ _ a4.2) hy hstate hwstate
  have k2 := h2 t b2 _ _ (F.scaled t) 1 (fun _ => A) vf (∑ i, y i) q hS hS' hAcell (h5 t b5 _ _ _ _ fun _ => hAball) (h6 t b6 _ _ _ _ fun _ => hAball) hy hy hstate
  have hnear : nbhd (𝒞'.r₀ * t) A ⊆ timeReg D d t := by
    rintro ⟨i, p⟩ ⟨p', hp', hpp⟩
    refine ⟨z i, hzt i, ?_⟩
    have d1 : dist p' (z i) ≤ t ^ (1 / 2 : ℝ) := hp'
    have d2 : dist p p' ≤ 𝒞'.r₀ * t := hpp
    change dist p (z i) ≤ d * t / 3
    have hdt : 0 < d * t := mul_pos hd0 ht0
    exact (dist_triangle _ p' _).trans (by linarith)
  have hAsub : A ⊆ timeReg D d t := (Clus.subset_nbhd (by positivity) A).trans hnear
  have hsep : SeparatedBy β ((P'.ε₂ + 3 * 𝒞'.r₀) * t) A := by
    intro p hp p' hp' hne hpβ
    have d1 : dist p.2 (z p.1) ≤ t ^ (1 / 2 : ℝ) := hp
    have d2 : dist p'.2 (z p'.1) ≤ t ^ (1 / 2 : ℝ) := hp'
    have d3 := farReg_sep β hd ht0.le _ (hzt p.1) _ (hzt p'.1) hne hpβ
    change d * t ≤ dist (z p.1) (z p'.1) at d3
    have d4 : dist (z p.1) (z p'.1) ≤ dist p.2 (z p.1) + dist p.2 p'.2 + dist p'.2 (z p'.1) := by
      calc dist (z p.1) (z p'.1) ≤ dist (z p.1) p.2 + dist p.2 (z p'.1) := dist_triangle _ _ _
        _ ≤ dist (z p.1) p.2 + (dist p.2 p'.2 + dist p'.2 (z p'.1)) := by gcongr; exact dist_triangle _ _ _
        _ = _ := by rw [dist_comm (z p.1) p.2]; ring
    have d5 : P'.ε₂ * t ≤ e * t := mul_le_mul_of_nonneg_right hP'2 ht0.le
    have hdt : 0 < d * t := mul_pos hd0 ht0
    have d6 : (P'.ε₂ + 3 * 𝒞'.r₀) * t = P'.ε₂ * t + 3 * (𝒞'.r₀ * t) := by ring
    rw [d6]
    linarith
  have k3 := h3 t b3 (Fin n) κ β (F.scaled t) 1 A vf (∑ i, y i) q hS' hAcell hy hstate hsep (by rw [Fintype.card_fin]; exact hcard) hβ
    fun k o w l hl hin => hval k o w (sclPts t l) (room_scl t hl) fun c => by
      obtain ⟨p', hp', hpp⟩ := hin c
      have d1 : dist p' (z (o c)) ≤ t ^ (1 / 2 : ℝ) := hp'
      have d2 : dist (toPlane (l c).2.2) p' ≤ 𝒞'.r₀ * t := hpp
      obtain ⟨w', hw', hwz⟩ := hbW (o c)
      have hwz' : t • w' = z (o c) := hwz
      refine ⟨w', hw', ?_⟩
      have d3 : toPlane (t⁻¹ • (l c).2.2) - w' = t⁻¹ • (toPlane (l c).2.2 - t • w') := by
        rw [toPlane_smul, smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
      change dist (toPlane (t⁻¹ • (l c).2.2)) w' ≤ ρ
      rw [dist_eq_norm, d3, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_le_iff₀ ht0, ← dist_eq_norm, hwz']
      have d4 : 0 < ρ * t := mul_pos hρ ht0
      linarith [dist_triangle (toPlane (l c).2.2) p' (z (o c))]
  have htail : ‖u - S.KE ω A u‖ ≤ q * (t ^ N)⁻¹ := s4.trans (mul_le_mul_of_nonneg_left a8 hq0)
  have k4 : ‖S.Kread ω β (nbhd (𝒞'.r₀ * t) A) u - S.Kread ω β (timeReg D d t) u‖ ≤ 2 * (q * (t ^ N)⁻¹) := by
    rw [a5.2.2 _ hnear u, ← map_sub]
    refine (a5.1 _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [norm_sub_rev]
    exact (VelMain.norm_sub_KE_mono (Clus.subset_nbhd (by positivity) A) u).trans htail
  have htN : 0 ≤ (t ^ N)⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  swap
  · refine (VelMain.norm_sub_KE_mono hAsub u).trans (htail.trans (mul_le_mul_of_nonneg_right ?_ htN))
    have : 1 ≤ |C₁| + |C₂| + 2 * |C₃| + 2 := by linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃]
    nlinarith
  · -- put the steps together
    rw [mul_one] at k1 k2
    rw [rpow_nat_inv ht0.le] at k1 k2 k3
    have hvf' : T.comp1 vf = v := single_apply v
    set f₀ : T.Fam (Idx.single κ) := 𝒞.op t (wide P t _) (F.scaled t) vf with hf₀
    set f₁ : T.Fam (Idx.single κ) := 𝒞.op t (fun _ => A) (F.scaled t) vf with hf₁
    set f₂ : T.Fam (Idx.single κ) := 𝒞'.op t (fun _ => A) (F.scaled t) vf with hf₂
    have j1 : ‖Em.emb κ (valB f₀) - Em.emb κ (valB f₁)‖ ≤ C₁ * q * (t ^ N)⁻¹ := by
      rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev, ← map_sub]
      exact (norm_valB_le (f₁ - f₀)).trans k1
    have j2 : ‖Em.emb κ (valB f₁) - Em.emb κ (valB f₂)‖ ≤ C₂ * q * (t ^ N)⁻¹ := by
      rw [← map_sub, LinearIsometry.norm_map, ← map_sub]
      exact (norm_valB_le (f₁ - f₂)).trans k2
    have j3 : ‖Em.emb κ (valB f₂) - S.Kread ω β (nbhd (𝒞'.r₀ * t) A) u‖ ≤ C₃ * (1 + 1) * q * (t ^ N)⁻¹ := by
      have k3' : ‖Em.emb κ (valB f₂) - S.Kread ω β (nbhd (𝒞'.r₀ * t) A) (Em.emb (Fin n) (T.comp1 vf))‖ ≤ C₃ * (1 + 1) * q * (t ^ N)⁻¹ := k3
      rw [hvf'] at k3'
      exact k3'
    rw [symOpB_apply]
    exact four_steps hq0 htN j1 j2 j3 k4

/-- **The operator of the symbol is the product map** on the evolution of particle states, and the product map is isometric there. -/
theorem relabel_particles {β : Fin n → κ} (hβ : Function.Surjective β) (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {P : CalcParam} (hm : P.m = T.m) {M : ℕ → ℝ} {F : Sym (Idx.single (Fin n)) (Idx.single κ)}
    (hF : ∀ t ≥ 1, IsSym P M t 1 (F.scaled t)) {D K : Fin n → Set (ℝ × ℝ)} (hD : ∀ i, IsOpen (D i) ∧ Bornology.IsBounded (D i)) {d : ℝ} (hd0 : 0 < d) (hd : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, d ≤ dist x y)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ D i) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hval : ∀ (k : ℕ) (o : Fin k → Fin n) (u : Fin k → κ) (l : Fin k → Pt), Room P.m P.Y (1 / 6) l → (∀ c, ∃ w ∈ K (o c), dist (toPlane (l c).2.2) w ≤ δ₀) → F () () k o u l = if u = β ∘ o ∧ Function.Surjective o then 1 else 0)
    {y : Fin n → ℝ} (hy : ∀ i, T.m ≤ y i) (hyP : 2 * ∑ i, y i ≤ P.Y) {x : Fin n → T.H} (hx : ∀ i, x i ∈ T.particles) (hv : ∀ i, T.spec (x i) {k | velocityOf k ∉ K i} = 0) (hE : ∀ i, T.spec (x i) {k | y i < k.2.2} = 0) :
    Tendsto (fun t : ℝ => ‖symOpB (𝒦 P hm) F t (T.evol t (HT.tp x)) - S.Kread ω β (timeReg D d t) (Em.emb (Fin n) (T.evol t (HT.tp x)))‖) atTop (nhds 0) := by
  have hb := fun i => (hD i).2
  obtain ⟨δ', hδ', hδ1⟩ := exists_radius (fun i => (hD i).1) hK
  set δ := min δ' δ₀ with hδdef
  have hδ : 0 < δ := lt_min hδ' hδ₀
  let W : Fin n → Set (ℝ × ℝ) := fun i => Metric.thickening (δ / 2) (K i)
  have hWs : ∀ i, ∀ p ∈ W i, ∀ p', dist p' p ≤ δ / 2 → ∃ z ∈ K i, dist p' z ≤ δ := fun i p hp p' hpp => by
    obtain ⟨z, hz, hpz⟩ := Metric.mem_thickening_iff.1 hp
    exact ⟨z, hz, (dist_triangle _ p _).trans (by linarith)⟩
  have hWD : ∀ i, W i ⊆ D i := fun i p hp => by
    obtain ⟨z, hz, hpz⟩ := hWs i p hp p (by rw [dist_self]; positivity)
    exact hδ1 i (Metric.mem_cthickening_of_dist_le _ z _ _ hz (hpz.trans (min_le_left _ _)))
  have hWval : ∀ (k : ℕ) (o : Fin k → Fin n) (u : Fin k → κ) (l : Fin k → Pt), Room P.m P.Y (1 / 6) l → (∀ c, ∃ w ∈ W (o c), dist (toPlane (l c).2.2) w ≤ δ / 2) → F () () k o u l = if u = β ∘ o ∧ Function.Surjective o then 1 else 0 :=
    fun k o u l hl h => hval k o u l hl fun c => by
      obtain ⟨w, hw, hwl⟩ := h c
      obtain ⟨z, hz, hzl⟩ := hWs _ w hw _ hwl
      exact ⟨z, hz, hzl.trans (min_le_right _ _)⟩
  have hWo : ∀ i, IsOpen (W i) := fun i => Metric.isOpen_thickening
  have hKW : ∀ i, K i ⊆ W i := fun i => Metric.self_subset_thickening (by positivity) _
  have hy2 : ∑ i, 2 * y i ≤ P.Y := by rw [← Finset.mul_sum]; exact hyP
  have hcard : (n : ℝ) * P.m ≤ 2 * P.Y := by
    have h1 : (n : ℝ) * T.m ≤ ∑ i, y i := by
      have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin n)) y T.m fun i _ => hy i
      rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have h2 := P.m_pos.trans_le P.Y_large
    rw [hm]; linarith
  have hstate := fun (x' : Fin n → T.H) (hx' : ∀ i, Strong Em (2 * y i) (x' i)) => relabel_state 𝒦 hβ h𝒦 hIn hω hm hF hb hd0 hd (half_pos hδ) hWD hWval hy2 hcard hx' (3 * n + 1)
  obtain ⟨B, hB0, hB⟩ := symOpB_bound (𝒦 P hm) hF
  have hlate := read_lateB (T := T) β hIn.lattice hω hb hd0 hd
  have hemb : ∀ v : T.HH (Fin n), ‖Em.emb (Fin n) v‖ = ‖v‖ := fun v => LinearIsometry.norm_map _ v
  -- the comparison
  let L₁ : ℝ → T.HH (Fin n) →L[ℂ] S.KK ω κ := fun t => symOpB (𝒦 P hm) F t - (S.Kread ω β (timeReg D d t)).comp (Em.emb (Fin n)).toContinuousLinearMap
  exact small_particles (Em := Em) (T := T) hIn hω (fun i => (hK i).1) hWo hKW hy L₁ (M := B + 2) (by positivity) (by
      filter_upwards [hB, hlate] with t a1 a2 v
      have h1 := a2.1 (Em.emb (Fin n) v)
      rw [hemb] at h1
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      exact add_le_add (a1 v) h1) (fun x' hx' => by
      obtain ⟨Q, hQ0, hQ⟩ := hstate x' hx'
      exact ⟨Q, hQ0, hQ.mono fun t ht b hb' => (ht b hb').1⟩) hx hv hE

end core

end IsingCompleteness.VelMain
