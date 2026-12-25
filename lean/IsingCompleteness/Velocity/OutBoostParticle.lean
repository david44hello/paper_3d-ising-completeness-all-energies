-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutCore
public import IsingCompleteness.Velocity.OutBoostSymbol
public import IsingCompleteness.Velocity.OutBoostOrbit
public import IsingCompleteness.Velocity.OutBoostStep

/-!
# Lemma 5.19 for several factors, for symbols that vanish on the one-point configurations

At late times particle states consist of one point in every factor. So a diagonal symbol that vanishes there, near the velocities that occur, gives operators that tend to zero on their evolution. The proof uses `small_particles`:
for translates of strongly localized vectors only the values of the symbol near the balls matter (`Calculus.far`), and there all points of a factor may be merged.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutBoost
open scoped BigOperators InnerProductSpace Pointwise
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section
variable {n : ℕ}

/-- Near a product of small balls about `t v_i` the symbol vanishes. -/
lemma dgS_near_zero {P : CalcParam} {M : ℕ → ℝ} {ξ : ∀ k : ℕ, (Fin k → Fin n) → (Fin k → Pt) → ℂ} {t : ℝ} (ht : 0 < t) (hS : IsSym P M t 1 (dgS ξ)) {V W : Fin n → Set (ℝ × ℝ)} {ρ : ℝ}
    (hWV : ∀ i, ∀ x ∈ W i, ∀ y, dist y x ≤ ρ → y ∈ V i) (hzero : ∀ (o : Equiv.Perm (Fin n)) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → (∀ i, toPlane (t⁻¹ • (l i).2.2) ∈ V (o i)) → ξ n o l = 0)
    {b : Fin n → Plane} (hb : ∀ i, b i ∈ t • W i) {s : ℝ} (hs1 : 3 * s ≤ P.ε₀ * t) (hs2 : s ≤ ρ * t) (w z : (Idx.single (Fin n)).W) {k : ℕ} (o u : Fin k → Fin n) {l : Fin k → Pt} (hl : Room P.m P.Y (1 / 6) l)
    (hin : ∀ c, dist (toPlane (l c).2.2) (b (o c)) ≤ s) : dgS ξ w z k o u l = 0 := by
  classical
  by_cases ho : o = u ∧ Function.Surjective o
  swap
  · exact congrFun (dgS_ne w z ho) l
  obtain ⟨rfl, ho⟩ := ho
  have hE : ∀ c, 0 < (l c).1 := fun c => by have := (hl.1 c).1; linarith [P.m_pos]
  obtain ⟨l', hM, hpos⟩ := exists_merged ho hE
  have hm := hS.merge w z k n o (fun i => i) (fun i => i) l l' ho hM hl fun c c' hc => ?_
  · have h1 : dgS ξ w z k o o l = dgS ξ w z n (fun i => i) (fun i => i) l' := hm
    have h2 : dgS ξ w z n (fun i => i) (fun i => i) l' = ξ n (fun i => i) l' := congrFun (dgS_self w z fun i => ⟨i, rfl⟩) l'
    rw [h1, h2]
    refine hzero (Equiv.refl _) l' (room_merged P.m_pos ho hM hl) fun j => ?_
    change toPlane (t⁻¹ • (l' j).2.2) ∈ V j
    obtain ⟨v, hv, hvb⟩ := hb j
    have hvb' : t • v = b j := hvb
    refine hWV j v hv _ ?_
    have hne : (Finset.univ.filter fun c => o c = j).Nonempty := by
      obtain ⟨c, hc⟩ := ho j
      exact ⟨c, by simp [hc]⟩
    have h2 := centre_mem hE hne (z := b j) (s := s) fun c hc => by
      have h3 := hin c
      rwa [(Finset.mem_filter.1 hc).2] at h3
    rw [← hpos j, ← hvb'] at h2
    have h4 : toPlane (t⁻¹ • (l' j).2.2) - v = t⁻¹ • (toPlane (l' j).2.2 - t • v) := by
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

end

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {n : ℕ} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- The operators of a symbol without growth are bounded, uniformly in the time. -/
lemma op_bound {P : CalcParam} (𝒞 : Calculus Em P) {M : ℕ → ℝ} {I J : Idx} {Ψ : ℝ → Sym I J} (hΨ : ∀ t ≥ 1, IsSym P M t 1 (Ψ t)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℝ in atTop, ∀ v, ‖𝒞.op t (wide P t _) (Ψ t) v‖ ≤ B * ‖v‖ := by
  obtain ⟨C₁, L₁, h1⟩ := 𝒞.norm_le M
  obtain ⟨L₂, h2⟩ := Tame.of_ball P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨|M 0| + |C₁|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop L₁, eventually_ge_atTop L₂, eventually_ge_atTop 1, out_wide_cell P I] with t a1 a2 a3 a4 v
  have hS := hΨ t a3
  have h3 := h1 t a1 _ _ _ 1 _ _ hS a4.1 (h2 t a2 _ _ _ _ a4.2) hS.supLE
  have h5 : t ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos a3 (by linarith [P.δ_pos])
  have h6 : 0 ≤ t ^ (-(P.δ / 4)) := by positivity
  refine (ContinuousLinearMap.le_of_opNorm_le _ h3 _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_one, mul_one]
  nlinarith [le_abs_self C₁, abs_nonneg C₁]

/-- **On states in small balls about `t v_i` the operator is negligible.** -/
theorem dgS_state (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {P : CalcParam} (hm : P.m = T.m) {M : ℕ → ℝ} {ξ : ℝ → ∀ k : ℕ, (Fin k → Fin n) → (Fin k → Pt) → ℂ}
    (hξ : ∀ t ≥ 1, IsSym P M t 1 (dgS (ξ t))) {V W : Fin n → Set (ℝ × ℝ)} (hb : ∀ i, Bornology.IsBounded (W i)) {ρ : ℝ} (hρ : 0 < ρ) (hWV : ∀ i, ∀ x ∈ W i, ∀ y, dist y x ≤ ρ → y ∈ V i)
    (hzero : ∀ (t : ℝ) (o : Equiv.Perm (Fin n)) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → (∀ i, toPlane (t⁻¹ • (l i).2.2) ∈ V (o i)) → ξ t n o l = 0)
    {y : Fin n → ℝ} (hy : ∑ i, y i ≤ P.Y) {x : Fin n → T.H} (hx : ∀ i, Strong Em (y i) (x i)) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℝ in atTop, ∀ b : Fin n → Graf.V2, (∀ i, ((b i 0, b i 1) : ℝ × ℝ) ∈ t • W i) →
      ‖(𝒦 P hm).op t (wide P t _) (dgS (ξ t)) (T.famSingle (Idx.single (Fin n)) () (HT.tp (fun i => T.U (sp (b i)) (x i)) : T.HH (Fin n)))‖ ≤ B * (t ^ N)⁻¹ := by
  classical
  obtain ⟨R, hR0, hR⟩ := exists_bound_all hb
  set e := ρ / 2 with he
  have he0 : 0 < e := by positivity
  set P' := finer P e he0 with hP'
  have hm' : P'.m = T.m := hm
  set 𝒞 := 𝒦 P hm with h𝒞
  set 𝒞' := 𝒦 P' hm' with h𝒞'
  have hr0 := 𝒞'.r₀_pos
  have hr1 : 𝒞'.r₀ ≤ P.ε₀ / 8 := 𝒞'.r₀_small.trans (min_le_left _ _)
  have hr2 : 𝒞'.r₀ ≤ e / 4 := 𝒞'.r₀_small.trans (min_le_right _ _)
  obtain ⟨q, hq0, hst⟩ := strong_states_tp Em hIn.lattice hω hx
  obtain ⟨C₁, L₁, h1⟩ := 𝒞.region M 1 one_pos N
  obtain ⟨C₂, L₂, h2⟩ := h𝒦 P P' hm hm' M 1 one_pos N
  obtain ⟨c', hc', C₃, L₃, h3⟩ := 𝒞'.far M 1 one_pos
  obtain ⟨L₄, h4⟩ := Tame.of_ball P 𝒞.r₀ 𝒞.r₀_pos.le
  obtain ⟨L₅, h5⟩ := Tame.of_ball P P.ε₀ P.ε₀_pos.le
  obtain ⟨L₆, h6⟩ := Tame.of_ball P' P'.ε₀ P'.ε₀_pos.le
  obtain ⟨L₇, h7⟩ := Tame.of_ball P' 𝒞'.r₀ 𝒞'.r₀_pos.le
  have hε₀ := P.ε₀_pos
  refine ⟨(|C₁| + |C₂| + |C₃|) * q, by positivity, ?_⟩
  filter_upwards [hst, eventually_ge_atTop (max (max L₁ L₂) (max L₃ (max L₄ (max L₅ (max L₆ L₇))))), eventually_ge_atTop 1, out_wide_cell P (Idx.single (Fin n)),
    sqrt_small (κ := min (P.ε₀ / 8) (e / 4)) (by positivity), linear_small P.δ P.δ_pos (R + 1), exp_beats hc' (show (0 : ℝ) < 1 / 20 by norm_num) N 1 one_pos] with t a1 a2 a3 a4 a6 a7 a8 b hbW
  have b1 : L₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans a2
  have b2 : L₂ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans a2
  have b0 := (le_max_right _ _).trans a2
  have b3 : L₃ ≤ t := (le_max_left _ _).trans b0
  have b0' := (le_max_right _ _).trans b0
  have b4 : L₄ ≤ t := (le_max_left _ _).trans b0'
  have b0'' := (le_max_right _ _).trans b0'
  have b5 : L₅ ≤ t := (le_max_left _ _).trans b0''
  have b0''' := (le_max_right _ _).trans b0''
  have b6 : L₆ ≤ t := (le_max_left _ _).trans b0'''
  have b7 : L₇ ≤ t := (le_max_right _ _).trans b0'''
  have ht0 : 0 < t := one_pos.trans_le a3
  have c1 : t ^ (1 / 2 : ℝ) ≤ P.ε₀ / 8 * t := a6.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le)
  have c2 : t ^ (1 / 2 : ℝ) ≤ e / 4 * t := a6.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht0.le)
  have c3 : 𝒞'.r₀ * t ≤ P.ε₀ / 8 * t := mul_le_mul_of_nonneg_right hr1 ht0.le
  have c4 : 𝒞'.r₀ * t ≤ e / 4 * t := mul_le_mul_of_nonneg_right hr2 ht0.le
  have c6 : e * t = ρ / 2 * t := rfl
  have c7 : 0 < ρ * t := mul_pos hρ ht0
  have c8 : 0 < P.ε₀ * t := mul_pos hε₀ ht0
  obtain ⟨s1, s2, s3, s4⟩ := a1 b
  set v : T.HH (Fin n) := HT.tp fun i => T.U (sp (b i)) (x i) with hv
  set z : Fin n → Plane := fun i => (b i 0, b i 1) with hz
  set A : Set (Fin n × Plane) := balls z fun _ => t ^ (1 / 2 : ℝ) with hA
  set vf : T.Fam (Idx.single (Fin n)) := T.famSingle (Idx.single (Fin n)) () v with hvf
  have hstate : IsState Em 1 t (∑ i, y i) q (I := Idx.single (Fin n)) (fun _ => A) vf := isState_single Em s1 s2 s3 s4
  have hzn : ∀ i, dist (z i) 0 ≤ R * t := fun i => by
    obtain ⟨w, hw, hwz⟩ := hbW i
    have hwz' : t • w = z i := hwz
    rw [← hwz', dist_zero_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hR i w hw) ht0.le
  have h12 : t ^ (1 / 2 : ℝ) ≤ t := by
    calc t ^ (1 / 2 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le a3 (by norm_num)
      _ = t := Real.rpow_one t
  have hAw : A ⊆ wide P t (Idx.single (Fin n)) () := fun p hp => by
    have d1 : dist p.2 (z p.1) ≤ t ^ (1 / 2 : ℝ) := hp
    change dist p.2 0 ≤ 4 * t ^ (1 + P.δ)
    exact (dist_triangle _ (z p.1) _).trans (by linarith [hzn p.1])
  have hAball : A ⊆ {p | dist p.2 0 ≤ Real.exp (2 * t ^ (1 / 100 : ℝ))} := hAw.trans (a4.2 ())
  have hAcell : IsCell (I := Idx.single (Fin n)) t (fun _ => A) := fun _ => ⟨fun _ => 0, hAball⟩
  have hwstate : IsState Em 1 t (∑ i, y i) q (wide P t (Idx.single (Fin n))) vf := isState_mono Em (fun _ => hAw) hstate
  have hS := hξ t a3
  have hS' : IsSym P' M t 1 (dgS (ξ t)) := isSym_finer he0 hS
  have k1 := h1 t b1 _ _ (dgS (ξ t)) 1 (fun _ => A) (wide P t _) vf (∑ i, y i) q hS hAcell a4.1 (h4 t b4 _ _ _ _ fun _ => hAball) (h4 t b4 _ _ _ _ a4.2) hy hstate hwstate
  have k2 := h2 t b2 _ _ (dgS (ξ t)) 1 (fun _ => A) vf (∑ i, y i) q hS hS' hAcell (h5 t b5 _ _ _ _ fun _ => hAball) (h6 t b6 _ _ _ _ fun _ => hAball) hy hy hstate
  have k3 := h3 t b3 _ _ (dgS (ξ t)) 1 (fun _ => A) vf (∑ i, y i) q hS' hAcell (h7 t b7 _ _ _ _ fun _ => hAball) hy hstate fun w w' k o u l hl hin =>
    dgS_near_zero ht0 hS hWV (hzero t) hbW (s := 𝒞'.r₀ * t + t ^ (1 / 2 : ℝ)) (by linarith) (by linarith) w w' o u hl fun c => by
      obtain ⟨p', hp', hpp⟩ := hin c
      have d1 : dist p' (z (o c)) ≤ t ^ (1 / 2 : ℝ) := hp'
      exact (dist_triangle _ p' _).trans (add_le_add hpp d1)
  have htN : 0 < t ^ N := by positivity
  have k4 : Real.exp (-(c' * t ^ (1 / 20 : ℝ))) ≤ (t ^ N)⁻¹ := by
    rw [one_mul] at a8
    rw [← one_div, le_div_iff₀ htN, mul_comm]; exact a8
  rw [mul_one, rpow_nat_inv ht0.le] at k1 k2
  rw [mul_one] at k3
  have hNi : 0 ≤ (t ^ N)⁻¹ := by positivity
  set f₀ := 𝒞.op t (wide P t _) (dgS (ξ t)) vf
  set f₁ := 𝒞.op t (fun _ => A) (dgS (ξ t)) vf
  set f₂ := 𝒞'.op t (fun _ => A) (dgS (ξ t)) vf
  have hsum : f₀ = -(f₁ - f₀) + (f₁ - f₂) + f₂ := by abel
  have hX : ∀ X : ℝ, X * q * (t ^ N)⁻¹ ≤ |X| * q * (t ^ N)⁻¹ := fun X => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self X) hq0) hNi
  have j3 : ‖f₂‖ ≤ |C₃| * q * (t ^ N)⁻¹ :=
    k3.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₃) hq0) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left k4 (by positivity)))
  rw [hsum]
  calc ‖-(f₁ - f₀) + (f₁ - f₂) + f₂‖ ≤ ‖f₁ - f₀‖ + ‖f₁ - f₂‖ + ‖f₂‖ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by rw [norm_neg])) le_rfl)
    _ ≤ |C₁| * q * (t ^ N)⁻¹ + |C₂| * q * (t ^ N)⁻¹ + |C₃| * q * (t ^ N)⁻¹ := add_le_add (add_le_add (k1.trans (hX C₁)) (k2.trans (hX C₂))) j3
    _ = _ := by ring

/-- **Lemma 5.19 for several factors:** a symbol that vanishes for one point in every factor, near the velocities that occur, gives operators that tend to zero on the evolution of particle states. -/
theorem particles_symbol (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {P : CalcParam} (hm : P.m = T.m) {M : ℕ → ℝ} {ξ : ℝ → ∀ k : ℕ, (Fin k → Fin n) → (Fin k → Pt) → ℂ}
    (hξ : ∀ t ≥ 1, IsSym P M t 1 (dgS (ξ t))) {V K : Fin n → Set (ℝ × ℝ)} (hK : ∀ i, IsCompact (K i)) (hV : ∀ i, IsOpen (V i) ∧ K i ⊆ V i)
    (hzero : ∀ (t : ℝ) (o : Equiv.Perm (Fin n)) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → (∀ i, toPlane (t⁻¹ • (l i).2.2) ∈ V (o i)) → ξ t n o l = 0)
    {y : Fin n → ℝ} (hy : ∀ i, T.m ≤ y i) (hyP : 2 * ∑ i, y i ≤ P.Y) {x : Fin n → T.H} (hx : ∀ i, x i ∈ T.particles) (hv : ∀ i, T.spec (x i) {k | velocityOf k ∉ K i} = 0) (hE : ∀ i, T.spec (x i) {k | y i < k.2.2} = 0) :
    Tendsto (fun t : ℝ => ‖(𝒦 P hm).op t (wide P t _) (dgS (ξ t)) (T.evolF (Idx.single (Fin n)) t (T.famSingle (Idx.single (Fin n)) () (HT.tp x : T.HH (Fin n))))‖) atTop (nhds 0) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_radius (D := V) (K := K) (fun i => (hV i).1) fun i => ⟨hK i, (hV i).2⟩
  let W : Fin n → Set (ℝ × ℝ) := fun i => Metric.thickening (δ / 2) (K i)
  have hWV : ∀ i, ∀ p ∈ W i, ∀ p', dist p' p ≤ δ / 2 → p' ∈ V i := fun i p hp p' hpp => by
    obtain ⟨z, hz, hpz⟩ := Metric.mem_thickening_iff.1 hp
    exact hδ' i (Metric.mem_cthickening_of_dist_le _ z _ _ hz ((dist_triangle _ p _).trans (by linarith)))
  have hWb : ∀ i, Bornology.IsBounded (W i) := fun i => (hK i).isBounded.thickening
  have hy2 : ∑ i, 2 * y i ≤ P.Y := by rw [← Finset.mul_sum]; exact hyP
  obtain ⟨B, hB0, hB⟩ := op_bound (𝒦 P hm) hξ
  let L : ℝ → T.HH (Fin n) →L[ℂ] T.Fam (Idx.single (Fin n)) := fun t => ((𝒦 P hm).op t (wide P t _) (dgS (ξ t))).comp (T.famSingle (Idx.single (Fin n)) ()).toContinuousLinearMap
  have r1 := small_particles (Em := Em) (T := T) hIn hω hK (fun i => Metric.isOpen_thickening) (fun i => Metric.self_subset_thickening (by positivity) _) hy L (W := W) hB0 (by
      filter_upwards [hB] with t a1 v
      refine (a1 _).trans (le_of_eq ?_)
      exact congrArg (B * ·) (LinearIsometry.norm_map (T.famSingle (Idx.single (Fin n)) ()) v)) (fun x' hx' => dgS_state 𝒦 h𝒦 hIn hω hm hξ hWb (half_pos hδ) hWV hzero hy2 hx' (3 * n + 1)) hx hv hE
  refine r1.congr fun t => ?_
  have h1 : T.evolF (Idx.single (Fin n)) t (T.famSingle (Idx.single (Fin n)) () (HT.tp x : T.HH (Fin n))) = T.famSingle (Idx.single (Fin n)) () (T.evol t (HT.tp x : T.HH (Fin n)) : T.HH (Fin n)) := evolF_single t _
  rw [h1]
  rfl

end IsingCompleteness.VelMain.OutBoost
