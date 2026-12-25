-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutState
public import IsingCompleteness.Velocity.OutLimit

/-!
# The operator of the symbol is the product map on the evolution of particle states

On states in small balls about `t v_i`, with velocities `v_i` that occur, the symbol only renames the factors. So the operator is the product map there, and with the superposition of translations this holds in the limit for all particle states.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace Pointwise
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

/-! ### Large times -/

lemma sqrt_small {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ t : ℝ in atTop, t ^ (1 / 2 : ℝ) ≤ κ * t := by
  filter_upwards [(tendsto_rpow_atTop (y := (1 / 2 : ℝ)) (by norm_num)).eventually_ge_atTop (1 / κ), eventually_gt_atTop 0] with t h1 h2
  have h3 : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by rw [← Real.rpow_add h2]; norm_num
  have h4 : 1 ≤ κ * t ^ (1 / 2 : ℝ) := by rw [div_le_iff₀ hκ] at h1; linarith
  have h5 : 0 ≤ t ^ (1 / 2 : ℝ) := by positivity
  calc t ^ (1 / 2 : ℝ) ≤ (κ * t ^ (1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) := le_mul_of_one_le_left h5 h4
    _ = κ * t := by rw [mul_assoc, h3]

lemma linear_small (δ : ℝ) (hδ : 0 < δ) (R : ℝ) : ∀ᶠ t : ℝ in atTop, R * t ≤ 4 * t ^ (1 + δ) := by
  filter_upwards [(tendsto_rpow_atTop hδ).eventually_ge_atTop R, eventually_gt_atTop 0] with t h1 h2
  rw [Real.rpow_add h2, Real.rpow_one]
  have h3 : 0 ≤ t ^ δ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 h2.le, mul_nonneg h2.le h3]

lemma exp_small (N : ℕ) : ∀ᶠ t : ℝ in atTop, Real.exp (-(1 * t ^ (1 / 20 : ℝ))) ≤ (t ^ N)⁻¹ := by
  have e1 := (isLittleO_exp_neg_mul_rpow_atTop one_pos (-(20 * N : ℝ))).comp_tendsto (tendsto_rpow_atTop (y := (1 / 20 : ℝ)) (by norm_num))
  filter_upwards [e1.bound one_pos, eventually_gt_atTop 0] with t ht h0
  simp only [Function.comp] at ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity), one_mul, ← Real.rpow_mul h0.le, neg_mul] at ht
  refine ht.trans (le_of_eq ?_)
  rw [← Real.rpow_natCast t N, ← Real.rpow_neg h0.le]
  congr 1
  ring

lemma rpow_nat_inv {t : ℝ} (ht : 0 ≤ t) (N : ℕ) : t ^ (-(N : ℝ)) = (t ^ N)⁻¹ := by rw [Real.rpow_neg ht, Real.rpow_natCast]

/-- Four small steps. -/
lemma four_steps {X : Type*} [NormedAddCommGroup X] {a₀ a₁ a₂ a₃ a₄ : X} {C₁ C₂ C₃ q τ : ℝ} (hq : 0 ≤ q) (hτ : 0 ≤ τ) (h1 : ‖a₀ - a₁‖ ≤ C₁ * q * τ) (h2 : ‖a₁ - a₂‖ ≤ C₂ * q * τ) (h3 : ‖a₂ - a₃‖ ≤ C₃ * (1 + 1) * q * τ)
    (h4 : ‖a₃ - a₄‖ ≤ 2 * (q * τ)) : ‖a₀ - a₄‖ ≤ (|C₁| + |C₂| + 2 * |C₃| + 2) * q * τ := by
  have hX : ∀ X : ℝ, X * q * τ ≤ |X| * q * τ := fun X => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self X) hq) hτ
  have e3 : C₃ * (1 + 1) * q * τ ≤ 2 * (|C₃| * q * τ) := by have := hX C₃; linarith
  have e4 : (|C₁| + |C₂| + 2 * |C₃| + 2) * q * τ = |C₁| * q * τ + |C₂| * q * τ + 2 * (|C₃| * q * τ) + 2 * (q * τ) := by ring
  have h5 := norm_sub_le_norm_sub_add_norm_sub a₀ a₁ a₄
  have h6 := norm_sub_le_norm_sub_add_norm_sub a₁ a₂ a₄
  have h7 := norm_sub_le_norm_sub_add_norm_sub a₂ a₃ a₄
  have h8 := hX C₁
  have h9 := hX C₂
  linarith

/-- The parameters with smaller distances. -/
noncomputable def finer (P : CalcParam) (e : ℝ) (he : 0 < e) : CalcParam where
  m := P.m
  Y := P.Y
  δ := P.δ
  ε₀ := min (P.ε₀ / 8) (e / 4)
  ε₂ := min P.ε₂ e
  m_pos := P.m_pos
  Y_large := P.Y_large
  δ_pos := P.δ_pos
  δ_small := P.δ_small
  ε₀_pos := lt_min (by linarith [P.ε₀_pos]) (by linarith)
  ε₀_small := by
    have h1 := P.ε₀_pos
    have h2 := P.ε₀_small
    refine le_min ?_ ?_
    · have := min_le_left (P.ε₀ / 8) (e / 4); linarith
    · have := min_le_right (P.ε₀ / 8) (e / 4); linarith

lemma isSym_finer {P : CalcParam} {e : ℝ} (he : 0 < e) {K : ℕ → ℝ} {L A : ℝ} {I J : Idx} {Ψ : Sym I J} (h : IsSym P K L A Ψ) : IsSym (finer P e he) K L A Ψ where
  scale_pos := h.scale_pos
  amp := h.amp
  perm := h.perm
  smooth := h.smooth
  row := h.row
  col := h.col
  merge w z n n' π o t l l' hπ hM hl hd := h.merge w z n n' π o t l l' hπ hM hl fun c c' hc => (hd c c' hc).trans (mul_le_mul_of_nonneg_right (by
    have h1 : (finer P e he).ε₀ ≤ P.ε₀ / 8 := min_le_left _ _
    linarith [P.ε₀_pos]) h.scale_pos.le)
  occupied := h.occupied
  sep w z n o t l hl h0 c c' hc := (mul_le_mul_of_nonneg_right (min_le_left P.ε₂ e) h.scale_pos.le).trans (h.sep w z n o t l hl h0 c c' hc)

/-! ### Where the symbol renames the factors -/

section rename
variable {n : ℕ}

/-- Near a product of balls about `t v_i` the symbol only renames the factors. -/
lemma rename_value (hn : 0 < n) {P : CalcParam} {M : ℕ → ℝ} {F : Sym (Idx.single (Fin n)) Idx.one} {t : ℝ} (ht : 0 < t) (hS : IsSym P M t 1 (F.scaled t)) {V W : Fin n → Set (ℝ × ℝ)} {ρ : ℝ}
    (hWV : ∀ i, ∀ x ∈ W i, ∀ y, dist y x ≤ ρ → y ∈ V i)
    (hone : ∀ (o : Equiv.Perm (Fin n)) (u : Fin n → Unit) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → (∀ i, toPlane (l i).2.2 ∈ V (o i)) → F () () n o u l = 1)
    {b : Fin n → Plane} (hb : ∀ i, b i ∈ t • W i) {s : ℝ} (hs1 : 3 * s ≤ P.ε₀ * t) (hs2 : s ≤ ρ * t) {k : ℕ} (o : Fin k → Fin n) (u : Fin k → Unit) {l : Fin k → Pt} (hl : Room P.m P.Y (1 / 6) l)
    (hin : ∀ c, dist (toPlane (l c).2.2) (b (o c)) ≤ s) : F.scaled t () () k o u l = if u = (fun _ : Fin n => ()) ∘ o ∧ Function.Surjective o then 1 else 0 := by
  classical
  by_cases ho : Function.Surjective o
  · rw [ite_eq_left ⟨rfl, ho⟩]
    have hE : ∀ c, 0 < (l c).1 := fun c => by have := (hl.1 c).1; linarith [P.m_pos]
    obtain ⟨l', hM, hpos⟩ := exists_merged ho hE
    have hm := hS.merge () () k n o (fun i => i) (fun _ => ()) l l' ho hM hl fun c c' hc => ?_
    · have h1 : F.scaled t () () k o u l = F.scaled t () () n (fun i => i) (fun _ => ()) l' := hm
      refine h1.trans ?_
      change F () () n (fun i => i) (fun _ => ()) (sclPts t l') = 1
      refine hone (Equiv.refl _) (fun _ => ()) (sclPts t l') (room_scl t (room_merged P.m_pos ho hM hl)) fun j => ?_
      change toPlane (t⁻¹ • (l' j).2.2) ∈ V j
      obtain ⟨w, hw, hwb⟩ := hb j
      have hwb' : t • w = b j := hwb
      refine hWV j w hw _ ?_
      have hne : (Finset.univ.filter fun c => o c = j).Nonempty := by
        obtain ⟨c, hc⟩ := ho j
        exact ⟨c, by simp [hc]⟩
      have h2 := centre_mem hE hne (z := b j) (s := s) fun c hc => by
        have h3 := hin c
        rwa [(Finset.mem_filter.1 hc).2] at h3
      rw [← hpos j, ← hwb'] at h2
      have h4 : toPlane (t⁻¹ • (l' j).2.2) - w = t⁻¹ • (toPlane (l' j).2.2 - t • w) := by
        rw [toPlane_smul, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      rw [dist_eq_norm, h4, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_le_iff₀ ht, ← dist_eq_norm]
      linarith
    · have h1 : dist (toPlane (l c).2.2) (toPlane (l c').2.2) ≤ 2 * s := by
        have h2 := hin c
        have h3 := hin c'
        rw [← hc] at h3
        exact (dist_triangle_right _ _ (b (o c))).trans (by linarith)
      have h2 := norm_le_dist _ _ h1
      linarith
  · rw [ite_eq_right fun h => ho h.2]
    by_contra h0
    exact ho (hS.occupied () () k o u l h0).1

end rename

/-! ### The comparison on states -/

section core
variable {n : ℕ} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- The operator of the symbol, as an operator into the row space. -/
noncomputable def symOp {P : CalcParam} (𝒞 : Calculus Em P) (F : Sym (Idx.single (Fin n)) Idx.one) (t : ℝ) : T.HH (Fin n) →L[ℂ] S.KK ω Unit :=
  (Em.emb Unit).toContinuousLinearMap.comp (valOne.comp ((𝒞.op t (wide P t _) (F.scaled t)).comp oneFamL))

lemma symOp_apply {P : CalcParam} (𝒞 : Calculus Em P) (F : Sym (Idx.single (Fin n)) Idx.one) (t : ℝ) (v : T.HH (Fin n)) :
    symOp 𝒞 F t v = Em.emb Unit (valOne (𝒞.op t (wide P t _) (F.scaled t) (oneFam v))) := rfl

lemma out_wide_cell (P : CalcParam) (I : Idx) : ∀ᶠ t : ℝ in atTop, IsCell t (wide P t I) ∧ ∀ w, wide P t I w ⊆ {x | dist x.2 0 ≤ Real.exp (2 * t ^ (1 / 100 : ℝ))} := by
  filter_upwards [eventually_cell P.δ 4] with t ht
  have h1 : ∀ w, wide P t I w ⊆ {x | dist x.2 0 ≤ Real.exp (2 * t ^ (1 / 100 : ℝ))} := fun w x hx => le_trans (show dist x.2 0 ≤ 4 * t ^ (1 + P.δ) from hx) ht
  exact ⟨fun w => ⟨fun _ => 0, h1 w⟩, h1⟩

/-- The operators are bounded, uniformly in the time. -/
lemma symOp_bound {P : CalcParam} (𝒞 : Calculus Em P) {M : ℕ → ℝ} {F : Sym (Idx.single (Fin n)) Idx.one} (hF : ∀ t ≥ 1, IsSym P M t 1 (F.scaled t)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℝ in atTop, ∀ v, ‖symOp 𝒞 F t v‖ ≤ B * ‖v‖ := by
  obtain ⟨C₁, L₁, h1⟩ := 𝒞.norm_le M
  obtain ⟨L₂, h2⟩ := Tame.of_ball P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨|M 0| + |C₁|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop L₁, eventually_ge_atTop L₂, eventually_ge_atTop 1, out_wide_cell P (Idx.single (Fin n))] with t a1 a2 a3 a4 v
  have hS := hF t a3
  have h3 := h1 t a1 _ _ _ 1 _ _ hS a4.1 (h2 t a2 _ _ _ _ a4.2) hS.supLE
  have h5 : t ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos a3 (by linarith [P.δ_pos])
  have h6 : 0 ≤ t ^ (-(P.δ / 4)) := by positivity
  rw [symOp_apply, LinearIsometry.norm_map]
  refine (norm_valOne_le _).trans ((ContinuousLinearMap.le_of_opNorm_le _ h3 _).trans ?_)
  rw [norm_oneFam]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_one, mul_one]
  nlinarith [le_abs_self C₁, abs_nonneg C₁]

set_option maxHeartbeats 1000000 in
/-- **On states in small balls about `t v_i` the operator is the product map.** -/
theorem symOp_state (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hn : 0 < n) {P : CalcParam} (hm : P.m = T.m) {M : ℕ → ℝ} {F : Sym (Idx.single (Fin n)) Idx.one}
    (hF : ∀ t ≥ 1, IsSym P M t 1 (F.scaled t)) {D V W : Fin n → Set (ℝ × ℝ)} (hb : ∀ i, Bornology.IsBounded (D i)) {d : ℝ} (hd0 : 0 < d) (hd : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, d ≤ dist x y)
    {ρ : ℝ} (hρ : 0 < ρ) (hWV : ∀ i, ∀ x ∈ W i, ∀ y, dist y x ≤ ρ → y ∈ V i) (hWD : ∀ i, W i ⊆ D i)
    (hone : ∀ (o : Equiv.Perm (Fin n)) (u : Fin n → Unit) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → (∀ i, toPlane (l i).2.2 ∈ V (o i)) → F () () n o u l = 1)
    {y : Fin n → ℝ} (hy : ∑ i, y i ≤ P.Y) (hcard : (n : ℝ) * P.m ≤ 2 * P.Y) {x : Fin n → T.H} (hx : ∀ i, Strong Em (y i) (x i)) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℝ in atTop, ∀ b : Fin n → Graf.V2, (∀ i, ((b i 0, b i 1) : ℝ × ℝ) ∈ t • W i) →
      ‖symOp (𝒦 P hm) F t (HT.tp fun i => T.U (sp (b i)) (x i)) - S.Kread ω (fun _ : Fin n => ()) (timeReg D d t) (Em.emb (Fin n) (HT.tp fun i => T.U (sp (b i)) (x i)))‖ ≤ B * (t ^ N)⁻¹ ∧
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
  filter_upwards [hst, eventually_ge_atTop (max (max L₁ L₂) (max L₃ (max L₄ (max L₅ L₆)))), eventually_ge_atTop 1, out_wide_cell P (Idx.single (Fin n)), read_late (T := T) hIn.lattice hω hb hd0 hd,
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
  have hsep : SeparatedBy (fun _ : Fin n => ()) ((P'.ε₂ + 3 * 𝒞'.r₀) * t) A := by
    intro p hp p' hp' hne _
    have d1 : dist p.2 (z p.1) ≤ t ^ (1 / 2 : ℝ) := hp
    have d2 : dist p'.2 (z p'.1) ≤ t ^ (1 / 2 : ℝ) := hp'
    have d3 := farReg_sep (fun _ : Fin n => ()) hd ht0.le _ (hzt p.1) _ (hzt p'.1) hne rfl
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
  have k3 := h3 t b3 (Fin n) Unit (fun _ => ()) (F.scaled t) 1 A vf (∑ i, y i) q hS' hAcell hy hstate hsep (by rw [Fintype.card_fin]; exact hcard) (fun _ => ⟨⟨0, hn⟩, rfl⟩)
    fun k o w l hl hin => rename_value hn ht0 hS hWV hone hbW (s := 𝒞'.r₀ * t + t ^ (1 / 2 : ℝ)) (by linarith) (by linarith) o w hl fun c => by
      obtain ⟨p', hp', hpp⟩ := hin c
      have d1 : dist p' (z (o c)) ≤ t ^ (1 / 2 : ℝ) := hp'
      exact (dist_triangle _ p' _).trans (add_le_add hpp d1)
  have htail : ‖u - S.KE ω A u‖ ≤ q * (t ^ N)⁻¹ := s4.trans (mul_le_mul_of_nonneg_left a8 hq0)
  have k4 : ‖S.Kread ω (fun _ : Fin n => ()) (nbhd (𝒞'.r₀ * t) A) u - S.Kread ω (fun _ : Fin n => ()) (timeReg D d t) u‖ ≤ 2 * (q * (t ^ N)⁻¹) := by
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
    set f₀ : T.Fam Idx.one := 𝒞.op t (wide P t _) (F.scaled t) vf with hf₀
    set f₁ : T.Fam Idx.one := 𝒞.op t (fun _ => A) (F.scaled t) vf with hf₁
    set f₂ : T.Fam Idx.one := 𝒞'.op t (fun _ => A) (F.scaled t) vf with hf₂
    have j1 : ‖Em.emb Unit (valOne f₀) - Em.emb Unit (valOne f₁)‖ ≤ C₁ * q * (t ^ N)⁻¹ := by
      rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev, ← map_sub]
      exact (norm_valOne_le (f₁ - f₀)).trans k1
    have j2 : ‖Em.emb Unit (valOne f₁) - Em.emb Unit (valOne f₂)‖ ≤ C₂ * q * (t ^ N)⁻¹ := by
      rw [← map_sub, LinearIsometry.norm_map, ← map_sub]
      exact (norm_valOne_le (f₁ - f₂)).trans k2
    have j3 : ‖Em.emb Unit (valOne f₂) - S.Kread ω (fun _ : Fin n => ()) (nbhd (𝒞'.r₀ * t) A) u‖ ≤ C₃ * (1 + 1) * q * (t ^ N)⁻¹ := by
      have k3' : ‖Em.emb Unit (valOne f₂) - S.Kread ω (fun _ : Fin n => ()) (nbhd (𝒞'.r₀ * t) A) (Em.emb (Fin n) (T.comp1 vf))‖ ≤ C₃ * (1 + 1) * q * (t ^ N)⁻¹ := k3
      rw [hvf'] at k3'
      exact k3'
    rw [symOp_apply]
    exact four_steps hq0 htN j1 j2 j3 k4

/-- **The operator of the symbol is the product map** on the evolution of particle states, and the product map is isometric there. -/
theorem symOp_particles (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hn : 0 < n) {P : CalcParam} (hm : P.m = T.m) {M : ℕ → ℝ} {F : Sym (Idx.single (Fin n)) Idx.one}
    (hF : ∀ t ≥ 1, IsSym P M t 1 (F.scaled t)) {D V K : Fin n → Set (ℝ × ℝ)} (hD : ∀ i, IsOpen (D i) ∧ Bornology.IsBounded (D i)) {d : ℝ} (hd0 : 0 < d) (hd : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, d ≤ dist x y)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ D i) (hV : ∀ i, IsOpen (V i) ∧ K i ⊆ V i)
    (hone : ∀ (o : Equiv.Perm (Fin n)) (u : Fin n → Unit) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → (∀ i, toPlane (l i).2.2 ∈ V (o i)) → F () () n o u l = 1)
    {y : Fin n → ℝ} (hy : ∀ i, T.m ≤ y i) (hyP : 2 * ∑ i, y i ≤ P.Y) {x : Fin n → T.H} (hx : ∀ i, x i ∈ T.particles) (hv : ∀ i, T.spec (x i) {k | velocityOf k ∉ K i} = 0) (hE : ∀ i, T.spec (x i) {k | y i < k.2.2} = 0) :
    Tendsto (fun t : ℝ => ‖symOp (𝒦 P hm) F t (T.evol t (HT.tp x)) - S.Kread ω (fun _ : Fin n => ()) (timeReg D d t) (Em.emb (Fin n) (T.evol t (HT.tp x)))‖) atTop (nhds 0) ∧
      Tendsto (fun t : ℝ => ‖S.Kread ω (fun _ : Fin n => ()) (timeReg D d t) (Em.emb (Fin n) (T.evol t (HT.tp x)))‖) atTop (nhds (∏ i, ‖x i‖)) := by
  have hb := fun i => (hD i).2
  obtain ⟨δ, hδ, hδ'⟩ := exists_radius (D := fun i => V i ∩ D i) (K := K) (fun i => (hV i).1.inter (hD i).1) fun i => ⟨(hK i).1, Set.subset_inter (hV i).2 (hK i).2⟩
  let W : Fin n → Set (ℝ × ℝ) := fun i => Metric.thickening (δ / 2) (K i)
  have hWs : ∀ i, ∀ p ∈ W i, ∀ p', dist p' p ≤ δ / 2 → p' ∈ V i ∩ D i := fun i p hp p' hpp => by
    obtain ⟨z, hz, hpz⟩ := Metric.mem_thickening_iff.1 hp
    exact hδ' i (Metric.mem_cthickening_of_dist_le _ z _ _ hz ((dist_triangle _ p _).trans (by linarith)))
  have hWV : ∀ i, ∀ p ∈ W i, ∀ p', dist p' p ≤ δ / 2 → p' ∈ V i := fun i p hp p' h => (hWs i p hp p' h).1
  have hWD : ∀ i, W i ⊆ D i := fun i p hp => (hWs i p hp p (by rw [dist_self]; positivity)).2
  have hWo : ∀ i, IsOpen (W i) := fun i => Metric.isOpen_thickening
  have hKW : ∀ i, K i ⊆ W i := fun i => Metric.self_subset_thickening (by positivity) _
  have hy2 : ∑ i, 2 * y i ≤ P.Y := by rw [← Finset.mul_sum]; exact hyP
  have hcard : (n : ℝ) * P.m ≤ 2 * P.Y := by
    have h1 : (n : ℝ) * T.m ≤ ∑ i, y i := by
      have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin n)) y T.m fun i _ => hy i
      rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have h2 := P.m_pos.trans_le P.Y_large
    rw [hm]; linarith
  have hstate := fun (x' : Fin n → T.H) (hx' : ∀ i, Strong Em (2 * y i) (x' i)) => symOp_state 𝒦 h𝒦 hIn hω hn hm hF hb hd0 hd (half_pos hδ) hWV hWD hone hy2 hcard hx' (3 * n + 1)
  obtain ⟨B, hB0, hB⟩ := symOp_bound (𝒦 P hm) hF
  have hlate := read_late (T := T) hIn.lattice hω hb hd0 hd
  have hemb : ∀ v : T.HH (Fin n), ‖Em.emb (Fin n) v‖ = ‖v‖ := fun v => LinearIsometry.norm_map _ v
  -- the comparison
  let L₁ : ℝ → T.HH (Fin n) →L[ℂ] S.KK ω Unit := fun t => symOp (𝒦 P hm) F t - (S.Kread ω (fun _ : Fin n => ()) (timeReg D d t)).comp (Em.emb (Fin n)).toContinuousLinearMap
  have r1 := small_particles (Em := Em) (T := T) hIn hω (fun i => (hK i).1) hWo hKW hy L₁ (M := B + 2) (by positivity) (by
      filter_upwards [hB, hlate] with t a1 a2 v
      have h1 := a2.1 (Em.emb (Fin n) v)
      rw [hemb] at h1
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      exact add_le_add (a1 v) h1) (fun x' hx' => by
      obtain ⟨Q, hQ0, hQ⟩ := hstate x' hx'
      exact ⟨Q, hQ0, hQ.mono fun t ht b hb' => (ht b hb').1⟩) hx hv hE
  -- the part outside of the regions
  let L₂ : ℝ → T.HH (Fin n) →L[ℂ] S.KK ω (Fin n) := fun t => (ContinuousLinearMap.id ℂ _ - S.KE ω (timeReg D d t)).comp (Em.emb (Fin n)).toContinuousLinearMap
  have r2 := small_particles (Em := Em) (T := T) hIn hω (fun i => (hK i).1) hWo hKW hy L₂ (M := 1) zero_le_one (Eventually.of_forall fun t v => by
      rw [one_mul, ← hemb v]
      exact VelMain.norm_sub_KE_le (timeReg D d t) (Em.emb (Fin n) v)) (fun x' hx' => by
      obtain ⟨Q, hQ0, hQ⟩ := hstate x' hx'
      exact ⟨Q, hQ0, hQ.mono fun t ht b hb' => (ht b hb').2⟩) hx hv hE
  refine ⟨r1, ?_⟩
  -- the product map is almost isometric
  set X := ∏ i, ‖x i‖ with hX
  have hX0 : 0 ≤ X := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hn' : ∀ t, ‖Em.emb (Fin n) (T.evol t (HT.tp x))‖ = X := fun t => by rw [hemb, norm_evol, HT.norm_tp]
  have r3 : Tendsto (fun t : ℝ => ‖S.KE ω (timeReg D d t) (Em.emb (Fin n) (T.evol t (HT.tp x)))‖) atTop (nhds X) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) r2)
    have h1 := abs_norm_sub_norm_le (S.KE ω (timeReg D d t) (Em.emb (Fin n) (T.evol t (HT.tp x)))) (Em.emb (Fin n) (T.evol t (HT.tp x)))
    rw [hn'] at h1
    rw [Real.norm_eq_abs]
    refine h1.trans (le_of_eq ?_)
    rw [norm_sub_rev]; rfl
  have r4 : Tendsto (fun t : ℝ => ‖S.Kread ω (fun _ : Fin n => ()) (timeReg D d t) (Em.emb (Fin n) (T.evol t (HT.tp x)))‖ ^ 2) atTop (nhds (X ^ 2)) := by
    have h1 : Tendsto (fun t : ℝ => t ^ (-(1 : ℝ)) * X ^ 2) atTop (nhds (0 * X ^ 2)) := (tendsto_rpow_neg_atTop one_pos).mul_const _
    rw [zero_mul] at h1
    have h2 : Tendsto (fun t : ℝ => ‖S.Kread ω (fun _ : Fin n => ()) (timeReg D d t) (Em.emb (Fin n) (T.evol t (HT.tp x)))‖ ^ 2 - ‖S.KE ω (timeReg D d t) (Em.emb (Fin n) (T.evol t (HT.tp x)))‖ ^ 2) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [hlate] with t ht
      have h3 := ht.2.1 (Em.emb (Fin n) (T.evol t (HT.tp x)))
      rw [hn'] at h3
      exact h3
    have h4 := h2.add (r3.pow 2)
    simpa only [sub_add_cancel, zero_add] using h4
  have r5 := (Real.continuous_sqrt.tendsto _).comp r4
  rw [Real.sqrt_sq hX0] at r5
  exact r5.congr fun t => Real.sqrt_sq (norm_nonneg _)

end core

end IsingCompleteness.VelMain
