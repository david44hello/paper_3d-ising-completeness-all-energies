-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsVS

/-!
# States and families: elementary facts

The conditional expectations on the ultraproduct, states on larger regions, operators on families, and inequalities for large times.
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory

/-! ### Large times -/

theorem ev_exp (a C : ℝ) {b g : ℝ} (hb : 0 < b) (hg : 0 < g) : ∀ᶠ t : ℝ in atTop, C * t ^ a ≤ Real.exp (b * t ^ g) := by
  have h1 : Tendsto (fun t : ℝ => t ^ g) atTop atTop := tendsto_rpow_atTop hg
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / g) b hb).comp h1
  have h3 : ∀ᶠ t : ℝ in atTop, (t ^ g) ^ (a / g) * Real.exp (-b * t ^ g) < 1 / (|C| + 1) := h2.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h3, eventually_gt_atTop 0] with t ht ht0
  have h4 : (t ^ g) ^ (a / g) = t ^ a := by
    rw [← Real.rpow_mul ht0.le]
    congr 1
    field_simp
  rw [h4, lt_div_iff₀ (by positivity)] at ht
  have h5 : 0 < t ^ a := Real.rpow_pos_of_pos ht0 a
  have h6 : Real.exp (-b * t ^ g) * Real.exp (b * t ^ g) = 1 := by
    rw [← Real.exp_add]
    simp
  have h7 : 0 < Real.exp (b * t ^ g) := Real.exp_pos _
  have h8 : t ^ a * Real.exp (-b * t ^ g) * (|C| + 1) * Real.exp (b * t ^ g) = t ^ a * (|C| + 1) := by
    calc _ = t ^ a * (|C| + 1) * (Real.exp (-b * t ^ g) * Real.exp (b * t ^ g)) := by ring
      _ = _ := by rw [h6, mul_one]
  have h9 : t ^ a * (|C| + 1) ≤ Real.exp (b * t ^ g) := by
    rw [← h8]
    calc _ ≤ 1 * Real.exp (b * t ^ g) := mul_le_mul_of_nonneg_right ht.le h7.le
      _ = _ := one_mul _
  nlinarith [le_abs_self C]

/-- Exponentially small terms are smaller than powers. -/
theorem ev_exp_neg (a C : ℝ) {b g : ℝ} (hb : 0 < b) (hg : 0 < g) : ∀ᶠ t : ℝ in atTop, C * Real.exp (-(b * t ^ g)) ≤ t ^ a := by
  filter_upwards [ev_exp (-a) C hb hg, eventually_gt_atTop 0] with t ht ht0
  have h5 : 0 < t ^ a := Real.rpow_pos_of_pos ht0 a
  have h7 : 0 < Real.exp (b * t ^ g) := Real.exp_pos _
  rw [Real.rpow_neg ht0.le] at ht
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ h7]
  rw [← div_eq_mul_inv, div_le_iff₀ h5] at ht
  linarith

theorem ev_pow {g : ℝ} (hg : 0 < g) (C : ℝ) : ∀ᶠ t : ℝ in atTop, C ≤ t ^ g := (tendsto_rpow_atTop hg).eventually_ge_atTop C

theorem ev_all {p : ℝ → Prop} (h : ∀ᶠ t : ℝ in atTop, p t) : ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, p t := by
  obtain ⟨t₀, ht⟩ := eventually_atTop.1 h
  exact ⟨max t₀ 1, le_max_right _ _, fun t h => ht t ((le_max_left _ _).trans h)⟩

/-! ### Conditional expectations on the ultraproduct -/

section
variable {S : ScalingSequence} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

theorem eb_bdd (B : Set (ι × Plane)) : Ultra.OpBdd fun k => S.EB k B := ⟨1, fun k => norm_EB_le S k B⟩

theorem ke_comp {A B : Set (ι × Plane)} (h : A ⊆ B) (x : S.KK ω ι) : S.KE ω A (S.KE ω B x) = S.KE ω A x ∧ S.KE ω B (S.KE ω A x) = S.KE ω A x := by
  have h1 : (S.KE ω A).comp (S.KE ω B) = S.KE ω A := by
    refine (Ultra.map_comp _ _ (eb_bdd A) (eb_bdd B)).trans ?_
    exact congrArg (Ultra.map ω) (funext fun k => (EB_comp_of_subset S k A B h).1)
  have h2 : (S.KE ω B).comp (S.KE ω A) = S.KE ω A := by
    refine (Ultra.map_comp _ _ (eb_bdd B) (eb_bdd A)).trans ?_
    exact congrArg (Ultra.map ω) (funext fun k => (EB_comp_of_subset S k A B h).2)
  exact ⟨congrArg (fun T : S.KK ω ι →L[ℂ] S.KK ω ι => T x) h1, congrArg (fun T : S.KK ω ι →L[ℂ] S.KK ω ι => T x) h2⟩

theorem ke_inner (B : Set (ι × Plane)) (x y : S.KK ω ι) : ⟪S.KE ω B x, y⟫_ℂ = ⟪x, S.KE ω B y⟫_ℂ := by
  have h1 : ContinuousLinearMap.adjoint (S.KE ω B) = S.KE ω B := by
    refine (Ultra.adjoint_map _ (eb_bdd B)).trans ?_
    exact congrArg (Ultra.map ω) (funext fun k => (EB_isSelfAdjoint S k B).adjoint_eq)
  rw [← ContinuousLinearMap.adjoint_inner_left, h1]

/-- The conditional expectation is the best approximation. -/
theorem ke_best (B : Set (ι × Plane)) (x y : S.KK ω ι) (hy : S.KE ω B y = y) : ‖x - S.KE ω B x‖ ≤ ‖x - y‖ := by
  set z := x - y with hz
  have h1 : x - S.KE ω B x = z - S.KE ω B z := by
    rw [hz, map_sub, hy]
    abel
  rw [h1]
  have h2 : ⟪S.KE ω B z, z - S.KE ω B z⟫_ℂ = 0 := by
    rw [inner_sub_right, ← ke_inner, (ke_comp (subset_refl B) z).1, sub_self]
  have h3 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h2
  rw [add_sub_cancel] at h3
  have h4 : ‖z - S.KE ω B z‖ * ‖z - S.KE ω B z‖ ≤ ‖z‖ * ‖z‖ := by nlinarith [mul_self_nonneg ‖S.KE ω B z‖]
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 h4

theorem ke_tail_mono {A B : Set (ι × Plane)} (h : A ⊆ B) (x : S.KK ω ι) : ‖x - S.KE ω B x‖ ≤ ‖x - S.KE ω A x‖ := ke_best B x _ (ke_comp h x).2

end

/-! ### Operators on families -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {I : Idx}

theorem famMap_apply (A : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) (hA : ∀ w x, ‖A w x‖ ≤ ‖x‖) (v : T.Fam I) (w : I.W) : famMap T A v w = A w (v w) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hs : ∀ v : T.Fam I, Summable fun w => ‖A w (v w)‖ ^ (2 : ENNReal).toReal := fun v =>
    (((lp.memℓp v).summable hp).of_nonneg_of_le (fun w => by positivity) fun w => Real.rpow_le_rpow (norm_nonneg _) (hA w _) hp.le)
  let L : T.Fam I →ₗ[ℂ] T.Fam I :=
    { toFun := fun v => ⟨fun w => A w (v w), memℓp_gen (hs v)⟩
      map_add' := fun x y => lp.ext (funext fun w => (A w).map_add _ _)
      map_smul' := fun c x => lp.ext (funext fun w => (A w).map_smul _ _) }
  have hb : ∀ v, ‖L v‖ ≤ 1 * ‖v‖ := fun v => by
    rw [one_mul]
    refine lp.norm_le_of_tsum_le hp (norm_nonneg _) ?_
    rw [lp.norm_rpow_eq_tsum hp v]
    exact (hs v).tsum_le_tsum (fun w => Real.rpow_le_rpow (norm_nonneg _) (hA w _) hp.le) ((lp.memℓp v).summable hp)
  have hex : ∃ B : T.Fam I →L[ℂ] T.Fam I, ∀ v w, B v w = A w (v w) := ⟨L.mkContinuous 1 hb, fun v w => rfl⟩
  unfold famMap
  rw [dif_pos hex]
  exact hex.choose_spec v w

open Classical in
theorem famSingle_self (I : Idx) (w : I.W) (x : T.HH (I.ι w)) : T.famSingle I w x w = x := lp.single_apply_self (E := fun w : I.W => T.HH (I.ι w)) 2 w x

open Classical in
theorem famSingle_ne (I : Idx) (w : I.W) (x : T.HH (I.ι w)) (z : I.W) (h : z ≠ w) : T.famSingle I w x z = 0 := lp.single_apply_ne (E := fun w : I.W => T.HH (I.ι w)) 2 w x h

theorem evol_norm {ι : Type} [Fintype ι] (t : ℝ) (x : T.HH ι) : ‖T.evol t x‖ = ‖x‖ := HT.norm_map_of_isometry _ (fun _ => T.U_norm _) x

theorem evolF_apply (t : ℝ) (v : T.Fam I) (w : I.W) : T.evolF I t v w = T.evol t (v w) := famMap_apply _ (fun _ x => (evol_norm t x).le) v w

theorem evolF_norm (t : ℝ) (v : T.Fam I) : ‖T.evolF I t v‖ = ‖v‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  simp only [evolF_apply, evol_norm]

theorem evol_add {ι : Type} [Fintype ι] (s t : ℝ) (x : T.HH ι) : T.evol (s + t) x = T.evol s (T.evol t x) := by
  have h1 : (T.evol s : T.HH ι →L[ℂ] T.HH ι).comp (T.evol t) = T.evol (s + t) := by
    refine (HT.map_comp _ _).trans ?_
    refine congrArg HT.map (funext fun i => ContinuousLinearMap.ext fun x => ?_)
    change T.U (0, 0, -s) (T.U (0, 0, -t) x) = _
    rw [← T.U_add]
    congr 2
    ext <;> simp [add_comm]
  rw [← h1]
  rfl

theorem evol_zero {ι : Type} [Fintype ι] (x : T.HH ι) : T.evol 0 x = x := by
  have h1 : (T.evol 0 : T.HH ι →L[ℂ] T.HH ι) = ContinuousLinearMap.id ℂ _ := by
    refine Eq.trans (congrArg HT.map (funext fun i => ?_)) HT.map_id
    have : ((0 : ℝ), (0 : ℝ), -(0 : ℝ)) = 0 := by ext <;> simp
    rw [this, T.U_zero]
  rw [h1]
  rfl

theorem evolF_add (s t : ℝ) (v : T.Fam I) : T.evolF I (s + t) v = T.evolF I s (T.evolF I t v) :=
  lp.ext (funext fun w => by rw [evolF_apply, evolF_apply, evolF_apply, evol_add])

theorem evolF_zero (v : T.Fam I) : T.evolF I 0 v = v := lp.ext (funext fun w => by rw [evolF_apply, evol_zero])

theorem evolF_inner (t : ℝ) (u v : T.Fam I) : ⟪T.evolF I t u, T.evolF I t v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (T.evolF I t)).1 (evolF_norm t) u v

end

/-! ### States -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {I : Idx} {c L Y' q : ℝ} {B : Reg I} {v : T.Fam I}

theorem _root_.IsingCompleteness.IsState.q_nonneg (h : IsState Em c L Y' q B v) : 0 ≤ q := (norm_nonneg _).trans h.norm

theorem _root_.IsingCompleteness.IsState.mono_reg {B' : Reg I} (h : IsState Em c L Y' q B v) (hB : ∀ w, B w ⊆ B' w) : IsState Em c L Y' q B' v := by
  have h1 : ∀ w, ‖Em.emb _ (v w) - S.KE ω (B' w) (Em.emb _ (v w))‖ ^ 2 ≤ ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2 := fun w =>
    pow_le_pow_left₀ (norm_nonneg _) (ke_tail_mono (hB w) _) 2
  have h2 : Summable fun w => ‖Em.emb _ (v w) - S.KE ω (B' w) (Em.emb _ (v w))‖ ^ 2 := h.summable.of_nonneg_of_le (fun w => by positivity) h1
  exact ⟨h.occupied, h.energy, h.norm, h2, (h2.tsum_le_tsum h1 h.summable).trans h.tail⟩

theorem energiesIn_mono {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} {s s' : Set ℝ} {f : X} (h : EnergiesIn A s f) (hs : s ⊆ s') : EnergiesIn A s' f :=
  fun g hg h0 => h g hg fun E hE => h0 E (hs hE)

theorem _root_.IsingCompleteness.IsState.weaken {c' Y'' q' : ℝ} (h : IsState Em c L Y' q B v) (hL : 0 ≤ L) (hc : c' ≤ c) (hY : Y' ≤ Y'') (hq : q ≤ q') : IsState Em c' L Y'' q' B v := by
  have h1 : Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ Real.exp (-(c' * L ^ (1 / 20 : ℝ))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hL _)))
  have h2 : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q' * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) := mul_le_mul hq h1 (Real.exp_pos _).le ((IsState.q_nonneg h).trans hq)
  obtain ⟨u, hu, hu'⟩ := h.energy
  exact ⟨h.occupied, ⟨u, fun w => energiesIn_mono (hu w) (Iic_subset_Iic.2 hY), hu'.trans h2⟩, h.norm.trans hq, h.summable, h.tail.trans (pow_le_pow_left₀ (mul_nonneg (IsState.q_nonneg h) (Real.exp_pos _).le) h2 2)⟩

theorem _root_.IsingCompleteness.IsState.smul (h : IsState Em c L Y' q B v) (a : ℂ) : IsState Em c L Y' (‖a‖ * q) B (a • v) := by
  have h0 : ∀ (v : T.Fam I) w, (a • v) w = a • v w := fun _ _ => rfl
  have h1 : ∀ w, ‖Em.emb _ ((a • v) w) - S.KE ω (B w) (Em.emb _ ((a • v) w))‖ ^ 2 = ‖a‖ ^ 2 * ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2 := fun w => by
    rw [h0, map_smul, map_smul, ← smul_sub, norm_smul, mul_pow]
  obtain ⟨u, hu, hu'⟩ := h.energy
  refine ⟨fun w => ?_, ⟨a • u, fun w g hg h2 => ?_, ?_⟩, ?_, ?_, ?_⟩
  · have := h.occupied w
    unfold ScalingLimit.Occupied at this ⊢
    rw [h0, map_smul, this]
  · rw [h0, map_smul, hu w g hg h2, smul_zero]
  · rw [← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hu' (norm_nonneg _)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left h.norm (norm_nonneg _)
  · exact (h.summable.mul_left (‖a‖ ^ 2)).congr fun w => (h1 w).symm
  · have h3 : tailSq Em B (a • v) = ‖a‖ ^ 2 * tailSq Em B v := (tsum_congr h1).trans tsum_mul_left
    rw [h3]
    calc _ ≤ ‖a‖ ^ 2 * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2 := mul_le_mul_of_nonneg_left h.tail (by positivity)
      _ = _ := by ring

section single
variable {ι : Type} [Fintype ι] [DecidableEq ι]

instance : Fintype (Idx.single ι).W := inferInstanceAs (Fintype Unit)
instance : Subsingleton (Idx.single ι).W := inferInstanceAs (Subsingleton Unit)

/-- The only component. -/
abbrev one (ι : Type) [Fintype ι] [DecidableEq ι] : (Idx.single ι).W := ()

/-- The vector of a family with one component. -/
def val1 (v : T.Fam (Idx.single ι)) : T.HH ι := v (one ι)

/-- The region of a family with one component. -/
def reg1 (B : Reg (Idx.single ι)) : Set (ι × Plane) := B (one ι)

theorem single_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T2Space E] (f : (Idx.single ι).W → E) : ∑' w, f w = f (one ι) := by
  rw [tsum_fintype]
  exact Finset.sum_eq_single (one ι) (fun b _ hb => absurd (Subsingleton.elim b _) hb) fun h => absurd (Finset.mem_univ _) h

/-- For a family with one component the tail is one number. -/
theorem tailSq_single (B : Reg (Idx.single ι)) (v : T.Fam (Idx.single ι)) : tailSq Em B v = ‖Em.emb ι (val1 v) - S.KE ω (reg1 B) (Em.emb ι (val1 v))‖ ^ 2 := single_sum _

theorem isState_single {B : Reg (Idx.single ι)} {v : T.Fam (Idx.single ι)} (hq : 0 ≤ q) (h1 : T.Occupied (val1 v)) (h2 : EnergiesIn (T.stepH ι) (Iic Y') (val1 v))
    (h3 : ‖v‖ ≤ q) (h4 : ‖Em.emb ι (val1 v) - S.KE ω (reg1 B) (Em.emb ι (val1 v))‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) : IsState Em c L Y' q B v := by
  refine ⟨fun _ => h1, ⟨v, fun _ => h2, ?_⟩, h3, Summable.of_finite, ?_⟩
  · rw [sub_self, norm_zero]
    positivity
  · rw [tailSq_single]
    exact pow_le_pow_left₀ (norm_nonneg _) h4 2

theorem _root_.IsingCompleteness.IsState.tail_single {B : Reg (Idx.single ι)} {v : T.Fam (Idx.single ι)} (h : IsState Em c L Y' q B v) :
    ‖Em.emb ι (val1 v) - S.KE ω (reg1 B) (Em.emb ι (val1 v))‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by
  have h6 := h.tail
  rw [tailSq_single] at h6
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (IsState.q_nonneg h) (Real.exp_pos _).le)).1 h6

/-- The norm of a family with one component. -/
theorem fam_single (v : T.Fam (Idx.single ι)) : v = T.famSingle (Idx.single ι) (one ι) (val1 v) := by
  classical
  refine lp.ext (funext fun w => ?_)
  have h : w = one ι := rfl
  subst h
  exact (famSingle_self (Idx.single ι) (one ι) (val1 v)).symm

theorem norm_val1 (v : T.Fam (Idx.single ι)) : ‖val1 v‖ = ‖v‖ := by
  conv_rhs => rw [fam_single v]
  exact ((T.famSingle (Idx.single ι) (one ι)).norm_map _).symm

theorem inner_single (u v : T.Fam (Idx.single ι)) : ⟪u, v⟫_ℂ = ⟪val1 u, val1 v⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  exact single_sum _

end single

end

end IsingCompleteness.Vel
