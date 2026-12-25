-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingCompleteness.Defs.Theory

/-!
# Griffiths' first inequality and the monotone bound for local vectors

The spin correlations of the bulk law are not negative. So the norm of `φ(f₁) ⋯ φ(f_n) Ω` is at most the norm of
`φ(h₁) ⋯ φ(h_n) Ω` if `|f_l| ≤ h_l`.
-/

@[expose] public section

namespace IsingCompleteness.Span
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section finite
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All correlations against the weight `F` are nonnegative. -/
def Pos (F : Row V → ℝ) : Prop :=
  ∀ s : Multiset V, 0 ≤ ∑ σ : Row V, F σ * (s.map fun x => spin (σ x)).prod

lemma pos_one : Pos (fun _ : Row V => (1 : ℝ)) := by
  intro s
  have h1 : ∀ σ : Row V, (s.map fun x => spin (σ x)).prod = ∏ x : V, spin (σ x) ^ s.count x := by
    intro σ
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_subset (Finset.subset_univ _) fun x _ hx => ?_
    rw [Multiset.mem_toFinset] at hx
    rw [Multiset.count_eq_zero_of_notMem hx, pow_zero]
  simp only [one_mul, h1]
  have h2 : ∑ σ : V → Bool, ∏ x : V, spin (σ x) ^ s.count x = ∏ x : V, ∑ b : Bool, spin b ^ s.count x := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h2]
  refine Finset.prod_nonneg fun x _ => ?_
  simp only [Fintype.sum_bool, spin, ite_true, one_pow]
  rcases neg_one_pow_eq_or ℝ (s.count x) with h | h <;> simp [h]

lemma spin_mul_cases (a b : Bool) : spin a * spin b = 1 ∨ spin a * spin b = -1 := by
  cases a <;> cases b <;> simp [spin]

lemma exp_spin (c : ℝ) (a b : Bool) :
    Real.exp (c * (spin a * spin b)) = Real.cosh c + spin a * spin b * Real.sinh c := by
  rcases spin_mul_cases a b with h | h <;> rw [h]
  · rw [mul_one, one_mul, Real.cosh_add_sinh]
  · rw [mul_neg_one, neg_one_mul, ← sub_eq_add_neg, Real.cosh_sub_sinh]

lemma pos_mul_bond {F : Row V → ℝ} (hF : Pos F) {c : ℝ} (hc : 0 ≤ c) (x y : V) :
    Pos fun σ => F σ * Real.exp (c * (spin (σ x) * spin (σ y))) := by
  intro s
  have h : ∑ σ : Row V, F σ * Real.exp (c * (spin (σ x) * spin (σ y))) * (s.map fun x => spin (σ x)).prod =
      Real.cosh c * ∑ σ : Row V, F σ * (s.map fun x => spin (σ x)).prod +
      Real.sinh c * ∑ σ : Row V, F σ * ((x ::ₘ y ::ₘ s).map fun x => spin (σ x)).prod := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [exp_spin]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    ring
  rw [h]
  exact add_nonneg (mul_nonneg (Real.cosh_pos c).le (hF s))
    (mul_nonneg (Real.sinh_nonneg_iff.mpr hc) (hF _))

lemma pos_exp_bonds {ι : Type*} (t : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (x y : ι → V) :
    Pos fun σ : Row V => Real.exp (∑ i ∈ t, c i * (spin (σ (x i)) * spin (σ (y i)))) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (pos_one (V := V))
  | insert a t ha ih =>
    have h := pos_mul_bond ih (hc a) (x a) (y a)
    intro s
    convert h s using 3 with σ
    change Real.exp (∑ i ∈ insert a t, _) = _
    rw [Finset.sum_insert ha, add_comm, Real.exp_add]

end finite

lemma pos_cubeWeight {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : Pos (cubeWeight β n) := by
  classical
  have h := pos_exp_bonds (V := cube n) (Finset.univ : Finset (cube n × cube n))
    (fun p => β / 2 * if Adj p.1.1 p.2.1 then 1 else 0)
    (fun p => mul_nonneg (by linarith) (by split_ifs <;> norm_num)) (fun p => p.1) (fun p => p.2)
  convert h using 2 with σ
  unfold cubeWeight
  congr 1
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma measurableSet_agree (A : Finset Site) (η : Spins) : MeasurableSet {σ : Spins | AgreeOn A η σ} := by
  have : {σ : Spins | AgreeOn A η σ} = ⋂ x ∈ A, (fun σ : Spins => σ x) ⁻¹' {η x} := by
    ext σ
    simp only [AgreeOn, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h x hx => (h x hx).symm, fun h x hx => (h x hx).symm⟩
  rw [this]
  exact MeasurableSet.biInter A.countable_toSet fun x _ => measurable_pi_apply x (measurableSet_singleton _)

/-- Extension of a pattern on `A` by `true`. -/
def ext (A : Finset Site) (η : A → Bool) : Spins := fun x => if h : x ∈ A then η ⟨x, h⟩ else true

lemma ext_apply (A : Finset Site) (η : A → Bool) (a : A) : ext A η a.1 = η a := by
  unfold ext
  rw [dite_eq_left a.2]

lemma measurable_spin (x : Site) : Measurable fun σ : Spins => spin (σ x) :=
  (measurable_of_countable spin).comp (measurable_pi_apply x)

lemma abs_spin (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin]

section correlations
variable {β : ℝ} {μ : Measure Spins}

lemma integral_spins_eq {ι : Type*} [Fintype ι] (hμ : IsProbabilityMeasure μ) (i : ι → Site) (A : Finset Site)
    (hA : ∀ l, i l ∈ A) :
    ∫ σ, ∏ l, spin (σ (i l)) ∂μ =
      ∑ η : A → Bool, μ.real {σ | AgreeOn A (ext A η) σ} * ∏ l, spin (ext A η (i l)) := by
  have h1 : ∀ σ : Spins, ∏ l, spin (σ (i l)) =
      ∑ η : A → Bool, Set.indicator {σ | AgreeOn A (ext A η) σ} (fun _ => ∏ l, spin (ext A η (i l))) σ := by
    intro σ
    rw [Finset.sum_eq_single (fun a : A => σ a.1)]
    · rw [Set.indicator_of_mem]
      · refine Finset.prod_congr rfl fun l _ => ?_
        simp [ext, hA l]
      · intro x hx
        simp [ext, hx]
    · intro η _ hη
      refine Set.indicator_of_notMem (fun h => hη ?_) _
      funext a
      rw [← h a.1 a.2, ext_apply]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [integral_congr_ae (Eventually.of_forall h1), integral_finsetSum]
  · refine Finset.sum_congr rfl fun η _ => ?_
    rw [integral_indicator_const _ (measurableSet_agree _ _), smul_eq_mul]
  · intro η _
    exact (integrable_const _).indicator (measurableSet_agree _ _)

/-- **Griffiths' first inequality** for the bulk law. -/
lemma griffiths (hβ : 0 ≤ β) (hμ : IsBulkLaw β μ) {ι : Type*} [Fintype ι] (i : ι → Site) :
    0 ≤ ∫ σ, ∏ l, spin (σ (i l)) ∂μ := by
  classical
  set A : Finset Site := Finset.univ.image i with hAdef
  have hA : ∀ l, i l ∈ A := fun l => Finset.mem_image_of_mem i (Finset.mem_univ l)
  rw [integral_spins_eq hμ.1 i A hA]
  have hlim := tendsto_finsetSum (Finset.univ : Finset (A → Bool)) fun η _ =>
    (hμ.2 A (ext A η)).mul_const (∏ l, spin (ext A η (i l)))
  refine ge_of_tendsto hlim ?_
  have hsub : ∀ᶠ n : ℕ in atTop, A ⊆ cube n := by
    have : ∀ x ∈ A, ∀ᶠ n : ℕ in atTop, x ∈ cube n := by
      intro x _
      filter_upwards [eventually_ge_atTop (x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs)] with n hn
      simp only [cube, Finset.mem_product, Finset.mem_Icc]
      omega
    have := (Filter.eventually_all_finset A).mpr this
    filter_upwards [this] with n hn x hx using hn x hx
  filter_upwards [hsub] with n hn
  have hZ : 0 ≤ ∑ σ : cube n → Bool, cubeWeight β n σ :=
    Finset.sum_nonneg fun σ _ => (Real.exp_pos _).le
  have h := pos_cubeWeight hβ n ((Finset.univ : Finset ι).val.map fun l => (⟨i l, hn (hA l)⟩ : cube n))
  have key : ∑ η : A → Bool, (∑ σ : cube n → Bool,
        if ∀ x : cube n, x.1 ∈ A → σ x = ext A η x.1 then cubeWeight β n σ else 0) *
          ∏ l, spin (ext A η (i l)) = ∑ σ : Row (cube n), cubeWeight β n σ * ((Finset.univ.val.map
            fun l => (⟨i l, hn (hA l)⟩ : cube n)).map fun x => spin (σ x)).prod := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (fun a : A => σ ⟨a.1, hn a.2⟩)]
    · rw [ite_eq_left]
      · congr 1
        rw [Multiset.map_map]
        change _ = ∏ l, _
        refine Finset.prod_congr rfl fun l _ => ?_
        simp [ext, hA l]
      · intro x hx
        simp [ext, hx]
    · intro η _ hη
      rw [ite_eq_right, zero_mul]
      intro h
      apply hη
      funext a
      rw [h ⟨a.1, hn a.2⟩ a.2, ext_apply]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : ∑ η : A → Bool, (∑ σ : cube n → Bool,
        if ∀ x : cube n, x.1 ∈ A → σ x = ext A η x.1 then cubeWeight β n σ else 0) /
          (∑ σ : cube n → Bool, cubeWeight β n σ) * ∏ l, spin (ext A η (i l)) =
      (∑ σ : Row (cube n), cubeWeight β n σ * ((Finset.univ.val.map
            fun l => (⟨i l, hn (hA l)⟩ : cube n)).map fun x => spin (σ x)).prod) /
        ∑ σ : cube n → Bool, cubeWeight β n σ := by
    rw [← key, Finset.sum_div]
    refine Finset.sum_congr rfl fun η _ => ?_
    ring
  rw [h2]
  exact div_nonneg h hZ

end correlations

section field
variable (S : ScalingSequence)

/-- The site `i` in units of the scale. -/
noncomputable def pt (k : ℕ) (i : Site) : Vec3 := ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k)

lemma finite_sites (k : ℕ) (hk : 0 < S.R k) {f : Vec3 → ℝ} (hf : HasCompactSupport f) :
    (Function.support fun i : Site => f (pt S k i)).Finite := by
  obtain ⟨C, hC⟩ := hf.isCompact.isBounded.exists_norm_le
  have hR : (0 : ℝ) < S.R k := by exact_mod_cast hk
  have key : ∀ a : ℤ, |(a : ℝ) / S.R k| ≤ C → a ∈ Set.Icc (-⌈C * S.R k⌉) ⌈C * S.R k⌉ := by
    intro a ha
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR] at ha
    have h1 := (abs_le.mp ha)
    have h2 := Int.le_ceil (C * S.R k)
    constructor
    · have : (-(⌈C * S.R k⌉ : ℤ) : ℝ) ≤ a := by linarith
      exact_mod_cast this
    · have : (a : ℝ) ≤ ⌈C * S.R k⌉ := by linarith
      exact_mod_cast this
  refine Set.Finite.subset ((Set.finite_Icc (-⌈C * S.R k⌉) ⌈C * S.R k⌉).prod
    ((Set.finite_Icc (-⌈C * S.R k⌉) ⌈C * S.R k⌉).prod (Set.finite_Icc (-⌈C * S.R k⌉) ⌈C * S.R k⌉))) ?_
  intro i hi
  have h := hC _ (subset_tsupport f hi)
  simp only [pt, Prod.norm_def, Real.norm_eq_abs, sup_le_iff] at h
  exact ⟨key _ h.1, key _ h.2.1, key _ h.2.2⟩

lemma field_eq_sum (k : ℕ) {f : Vec3 → ℝ} (s : Finset Site)
    (hs : (Function.support fun i : Site => f (pt S k i)) ⊆ s) (σ : Spins) :
    S.field k f σ = ∑ i ∈ s, (S.fieldScale k)⁻¹ * f (pt S k i) * spin (σ i) := by
  unfold ScalingSequence.field
  rw [finsum_eq_sum_of_support_subset (s := s), Finset.mul_sum]
  · exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc]; rfl
  · intro i hi
    refine hs ?_
    intro h
    apply hi
    change f (pt S k i) = 0 at h
    change f (pt S k i) * _ = 0
    rw [h, zero_mul]

lemma integrable_spins (k : ℕ) {ι : Type*} [Fintype ι] (i : ι → Site) :
    Integrable (fun σ : Spins => ∏ l, spin (σ (i l))) (S.μ k) := by
  have := (S.bulk k).1
  refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun σ => ?_)
  · exact (Finset.measurable_prod _ fun l _ => measurable_spin (i l)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Finset.abs_prod]
    simp [abs_spin]

lemma moment_eq (k : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → Vec3 → ℝ) (s : Finset Site)
    (hs : ∀ l, (Function.support fun i : Site => u l (pt S k i)) ⊆ s) :
    ∫ σ, ∏ l, S.field k (u l) σ ∂(S.μ k) =
      ∑ i ∈ Fintype.piFinset fun _ : ι => s, (∏ l, (S.fieldScale k)⁻¹ * u l (pt S k (i l))) *
        ∫ σ, ∏ l, spin (σ (i l)) ∂(S.μ k) := by
  have h1 : ∀ σ, ∏ l, S.field k (u l) σ = ∑ i ∈ Fintype.piFinset fun _ : ι => s,
      (∏ l, (S.fieldScale k)⁻¹ * u l (pt S k (i l))) * ∏ l, spin (σ (i l)) := by
    intro σ
    simp_rw [field_eq_sum S k s (hs _) σ]
    rw [Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => (integrable_spins S k i).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- Moments of the lattice field are monotone in the modulus of the tests. -/
lemma moment_mono (k : ℕ) (hk : 0 < S.R k) {ι : Type*} [Fintype ι] (u h : ι → Vec3 → ℝ)
    (hu : ∀ l, HasCompactSupport (u l)) (hh : ∀ l, HasCompactSupport (h l)) (huh : ∀ l x, |u l x| ≤ h l x) :
    ∫ σ, ∏ l, S.field k (u l) σ ∂(S.μ k) ≤ ∫ σ, ∏ l, S.field k (h l) σ ∂(S.μ k) := by
  classical
  let s : Finset Site := Finset.univ.biUnion fun l =>
    (finite_sites S k hk (hu l)).toFinset ∪ (finite_sites S k hk (hh l)).toFinset
  rw [moment_eq S k u s, moment_eq S k h s]
  · refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (griffiths (S.β_mem k).1.le (S.bulk k) i)
    refine (le_abs_self _).trans ?_
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) fun l _ => ?_
    have h0 : 0 ≤ (S.fieldScale k)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (huh l _) h0
  · intro l x hx
    simp only [s, Finset.coe_biUnion, Set.mem_iUnion]
    exact ⟨l, by simp, by simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inr hx⟩
  · intro l x hx
    simp only [s, Finset.coe_biUnion, Set.mem_iUnion]
    exact ⟨l, by simp, by simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inl hx⟩

end field

section vectors
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The product of the smeared fields, as a complex function. -/
def prodF (n : ℕ) (x : Fin n → ℝ) : ℂ := ((∏ i, x i : ℝ) : ℂ)

lemma prodF_poly (n : ℕ) : PolyGrowth (prodF n) := by
  refine ⟨by unfold prodF; fun_prop, 1, n, fun x => ?_⟩
  rw [prodF, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod, one_mul]
  calc ∏ i, |x i| ≤ ∏ _i : Fin n, (1 + ‖x‖) := by
        refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
        have := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at this
        linarith
    _ = (1 + ‖x‖) ^ n := by simp

/-- The vector `φ(f₁) ⋯ φ(f_n) Ω`. -/
noncomputable def vec (n : ℕ) (f : Fin n → Vec3 → ℝ) : T.H := T.locVec n f (prodF n)

lemma continuous_reflectTime : Continuous reflectTime := by unfold reflectTime; fun_prop

lemma reflectTime_reflectTime (x : Vec3) : reflectTime (reflectTime x) = x := by simp [reflectTime]

lemma hasCompactSupport_reflect {f : Vec3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport fun x => f (reflectTime x) := by
  let e : Vec3 ≃ₜ Vec3 :=
    { toFun := reflectTime, invFun := reflectTime, left_inv := reflectTime_reflectTime,
      right_inv := reflectTime_reflectTime, continuous_toFun := continuous_reflectTime,
      continuous_invFun := continuous_reflectTime }
  exact hf.comp_homeomorph e

/-- Scalar products of local vectors are limits of real moments. -/
lemma vec_inner (n n' : ℕ) (f : Fin n → Vec3 → ℝ) (f' : Fin n' → Vec3 → ℝ) (hf : ∀ i, IsPosTest (f i))
    (hf' : ∀ i, IsPosTest (f' i)) :
    Tendsto (fun k => ((∫ σ, ∏ l : Fin n ⊕ Fin n', S.field k (Sum.elim (fun i x => f i (reflectTime x)) f' l) σ
      ∂(S.μ k) : ℝ) : ℂ)) atTop (nhds ⟪vec T n f, vec T n' f'⟫_ℂ) := by
  have h := T.locVec_inner n n' f f' (prodF n) (prodF n') hf hf' (prodF_poly n) (prodF_poly n')
  refine h.congr fun k => ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [prodF, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  push_cast
  simp

/-- **The monotone bound.** -/
lemma vec_norm_le (n : ℕ) (f h : Fin n → Vec3 → ℝ) (hf : ∀ i, IsPosTest (f i)) (hh : ∀ i, IsPosTest (h i))
    (hfh : ∀ i x, |f i x| ≤ h i x) : ‖vec T n f‖ ≤ ‖vec T n h‖ := by
  have h1 := (Complex.continuous_re.tendsto _).comp (vec_inner T n n f f hf hf)
  have h2 := (Complex.continuous_re.tendsto _).comp (vec_inner T n n h h hh hh)
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [T.R_tendsto.eventually_gt_atTop 0] with k hk
    simp only [Function.comp_apply, Complex.ofReal_re]
    refine moment_mono S k hk _ _ ?_ ?_ ?_
    · rintro (l | l)
      · exact hasCompactSupport_reflect (hf l).1.2
      · exact (hf l).1.2
    · rintro (l | l)
      · exact hasCompactSupport_reflect (hh l).1.2
      · exact (hh l).1.2
    · rintro (l | l) x
      · exact hfh l _
      · exact hfh l _)
  have e : ∀ v : T.H, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [e, e] at h3
  exact le_of_sq_le_sq h3 (norm_nonneg _)

end vectors

end IsingCompleteness.Span
