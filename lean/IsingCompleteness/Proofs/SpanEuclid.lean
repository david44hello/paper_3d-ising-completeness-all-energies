-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.ReconstructDefs
public import IsingCompleteness.Proofs.SpanModel
public import IsingCompleteness.Proofs.SpanLaplace

/-!
# The multipliers of ordered Euclidean products

The multiplier of a product factorizes, it decays, and translations of the tests act on it by exponentials. So a functional that
vanishes on all ordered products vanishes on all real translates of one good function, near every momentum with nonnegative
partial sums of the energies.
-/

@[expose] public section

namespace IsingCompleteness.Span
open scoped BigOperators Topology SchwartzMap ContDiff FourierTransform InnerProductSpace ComplexConjugate
open MeasureTheory Filter

/-- The cutoff at negative energies. -/
noncomputable def thc (s : ℝ) : ℝ := Real.smoothTransition (2 * (s + 1))

lemma thc_smooth : ContDiff ℝ (⊤ : ℕ∞) thc :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))
lemma thc_one (s : ℝ) (hs : -(1 / 2) ≤ s) : thc s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
lemma thc_zero (s : ℝ) (hs : s ≤ -1) : thc s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma thc_nonneg (s : ℝ) : 0 ≤ thc s := Real.smoothTransition.nonneg _
lemma thc_le_one (s : ℝ) : thc s ≤ 1 := Real.smoothTransition.le_one _

section multiplier
variable {n : ℕ}

/-- The energy of the fields from `l` on. -/
def sm (l : Fin n) (k : EE n) : ℝ := ∑ i ∈ Finset.Ici l, (k i).2.2

/-- The time before `l`. -/
def bef (τ : Fin n → ℝ) (l : Fin n) : ℝ := if h : 0 < l.1 then τ ⟨l.1 - 1, by omega⟩ else 0

lemma abel_sum (τ κ : Fin n → ℝ) : ∑ l, (τ l - bef τ l) * ∑ i ∈ Finset.Ici l, κ i = ∑ l, τ l * κ l := by
  have tel : ∀ m (hm : m < n), ∑ l ∈ Finset.Iic (⟨m, hm⟩ : Fin n), (τ l - bef τ l) = τ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have : Finset.Iic (⟨0, hm⟩ : Fin n) = {⟨0, hm⟩} := by ext x; simp [Fin.ext_iff, Fin.le_def]
      rw [this, Finset.sum_singleton]
      simp [bef]
    | succ m ih =>
      intro hm
      have hm' : m < n := by omega
      have : Finset.Iic (⟨m + 1, hm⟩ : Fin n) = insert ⟨m + 1, hm⟩ (Finset.Iic ⟨m, hm'⟩) := by
        ext x
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
        omega
      rw [this, Finset.sum_insert (by simp [Fin.le_def]), ih hm']
      simp [bef]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (s' := fun i => Finset.Iic i) (t' := Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, tel i.1 i.2]

/-- The Laplace-Fourier kernel. -/
noncomputable def Lk (k x : Vec3) : ℂ :=
  ((Real.exp (-(x.2.2 * k.2.2)) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((k.1 * x.1 + k.2.1 * x.2.1 : ℝ) : ℂ)))

/-- The Laplace-Fourier transform of a test. -/
noncomputable def Lf (f : Vec3 → ℝ) (k : Vec3) : ℂ := ∫ x, (f x : ℂ) * Lk k x

/-- The multiplier with the fixed cutoff. -/
noncomputable def Mf (f : Fin n → Vec3 → ℝ) (k : EE n) : ℂ := euclideanMultiplier n f thc k

/-- The constant in front. -/
noncomputable def cn (n : ℕ) : ℂ := ((2 * Real.pi : ℂ) ^ (3 * n))⁻¹

lemma cn_ne_zero (n : ℕ) : cn n ≠ 0 := by
  unfold cn
  exact inv_ne_zero (pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne'))

lemma prod_shape (F θ E : Fin n → ℝ) (c : Fin n → ℂ) :
    ∏ l, (((F l * θ l * E l : ℝ) : ℂ) * c l) = ((∏ l, θ l : ℝ) : ℂ) * ((∏ l, (F l : ℂ)) * ((∏ l, E l : ℝ) : ℂ) * ∏ l, c l) := by
  push_cast
  simp only [Finset.prod_mul_distrib]
  ring

lemma Mf_eq (f : Fin n → Vec3 → ℝ) (k : EE n) :
    Mf f k = cn n * ((∏ l, thc (sm l k) : ℝ) : ℂ) * ∏ l, Lf (f l) (k l) := by
  have h1 : ∏ l, Lf (f l) (k l) = ∫ x : EE n, ∏ l, ((f l (x l) : ℂ) * Lk (k l) (x l)) :=
    (integral_fintype_prod_volume_eq_prod (fun l (x : Vec3) => (f l x : ℂ) * Lk (k l) x)).symm
  have h4 := (integral_const_mul (μ := (volume : Measure (EE n))) (((∏ l, thc (sm l k) : ℝ) : ℂ))
    fun x : EE n => ∏ l, ((f l (x l) : ℂ) * Lk (k l) (x l))).symm
  rw [Mf, euclideanMultiplier, h1, mul_assoc, h4]
  refine congrArg₂ (fun a b : ℂ => a * b) rfl (integral_congr_ae (μ := (volume : Measure (EE n))) (Eventually.of_forall fun x => ?_))
  have h2 : ∏ l, Real.exp (-(((x l).2.2 - bef (fun l => (x l).2.2) l) * sm l k)) = ∏ l, Real.exp (-((x l).2.2 * (k l).2.2)) := by
    rw [← Real.exp_sum, ← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    congr 2
    exact abel_sum (fun l => (x l).2.2) fun l => (k l).2.2
  have h3 := prod_shape (fun l => f l (x l)) (fun l => thc (sm l k))
    (fun l => Real.exp (-(((x l).2.2 - bef (fun l => (x l).2.2) l) * sm l k)))
    (fun l => Complex.exp (-(Complex.I * (((k l).1 * (x l).1 + (k l).2.1 * (x l).2.1 : ℝ) : ℂ))))
  refine Eq.trans h3 ?_
  simp only
  rw [h2]
  congr 1
  simp only [Lk, Finset.prod_mul_distrib]
  push_cast
  ring

lemma Lk_add (k x a : Vec3) : Lk k (x + a) = Lk k x * Lk k a := by
  unfold Lk
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add, ← Complex.exp_add]
  congr 2
  · congr 1
    simp only [Prod.snd_add]
    ring
  · simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    ring

lemma Lf_translate (a : Vec3) (f : Vec3 → ℝ) (k : Vec3) : Lf (translate a f) k = Lk k a * Lf f k := by
  unfold Lf
  rw [← integral_const_mul, ← integral_sub_right_eq_self (fun x => Lk k a * ((f x : ℂ) * Lk k x)) a]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h := Lk_add k (x - a) a
  rw [sub_add_cancel] at h
  simp only [translate, h]
  ring

/-- The exponent of the kernel is linear. -/
noncomputable def LkL (k : Vec3) : Vec3 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ((-(x.2.2 * k.2.2) : ℝ) : ℂ) + -(Complex.I * ((k.1 * x.1 + k.2.1 * x.2.1 : ℝ) : ℂ))
      map_add' := by intro x y; simp; ring
      map_smul' := by intro c x; simp; ring }

lemma Lk_eq (k x : Vec3) : Lk k x = Complex.exp (LkL k x) := by
  change _ = Complex.exp (((-(x.2.2 * k.2.2) : ℝ) : ℂ) + -(Complex.I * ((k.1 * x.1 + k.2.1 * x.2.1 : ℝ) : ℂ)))
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  rfl

lemma contDiff_Lk (k : Vec3) : ContDiff ℝ (⊤ : ℕ∞) (Lk k) := by
  rw [show Lk k = fun x => Complex.exp (LkL k x) from funext (Lk_eq k)]
  exact (LkL k).contDiff.cexp

lemma fderiv_Lk (k x : Vec3) (i : Fin 2) : fderiv ℝ (Lk k) x (e3 i) = -(Complex.I * cp i (k.1, k.2.1)) * Lk k x := by
  have h : HasFDerivAt (Lk k) (Complex.exp (LkL k x) • LkL k) x := by
    rw [show Lk k = fun x => Complex.exp (LkL k x) from funext (Lk_eq k)]
    exact (LkL k).hasFDerivAt.cexp
  rw [h.fderiv, Lk_eq]
  change Complex.exp (LkL k x) * (((-((e3 i).2.2 * k.2.2) : ℝ) : ℂ) + -(Complex.I * ((k.1 * (e3 i).1 + k.2.1 * (e3 i).2.1 : ℝ) : ℂ))) = _
  unfold e3 cp
  split_ifs <;> simp <;> ring

lemma continuous_Lk2 : Continuous fun q : Vec3 × Vec3 => Lk q.1 q.2 := by
  unfold Lk
  refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ?_)).mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp ?_)).neg)
  · fun_prop
  · fun_prop

lemma integrable_test_Lk {f : Vec3 → ℝ} (hf : IsTest f) (k : Vec3) : Integrable fun x => (f x : ℂ) * Lk k x :=
  Continuous.integrable_of_hasCompactSupport ((Complex.continuous_ofReal.comp hf.1.continuous).mul (contDiff_Lk k).continuous)
    ((hf.2.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right)

lemma continuous_Lf {f : Vec3 → ℝ} (hf : IsTest f) : Continuous (Lf f) := by
  have h : Lf f = fun k => ∫ x in tsupport f, (f x : ℂ) * Lk k x := by
    funext k
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  rw [h]
  refine continuous_parametric_integral_of_continuous (f := fun k x => (f x : ℂ) * Lk k x) ?_ hf.2
  exact (Complex.continuous_ofReal.comp (hf.1.continuous.comp continuous_snd)).mul continuous_Lk2

/-- Derivatives in space multiply the transform by the momentum. -/
lemma Lf_dir {f : Vec3 → ℝ} (hf : IsTest f) (i : Fin 2) (k : Vec3) :
    Lf ((dirOp i).D f) k = Complex.I * cp i (k.1, k.2.1) * Lf f k := by
  have hFs : ContDiff ℝ (⊤ : ℕ∞) fun x => (f x : ℂ) := contDiff_ofReal.comp hf.1
  have hfd : ∀ x, fderiv ℝ (fun x => (f x : ℂ)) x (e3 i) = (((dirOp i).D f x : ℝ) : ℂ) := by
    intro x
    have h := Complex.ofRealCLM.hasFDerivAt.comp x (hf.1.differentiable (by simp) x).hasFDerivAt
    have h2 : fderiv ℝ (fun x => (f x : ℂ)) x = _ := h.fderiv
    rw [h2]
    rfl
  have hD : IsTest ((dirOp i).D f) :=
    ⟨(dirOp i).smooth f hf.1, IsCompact.of_isClosed_subset hf.2 (isClosed_tsupport _) ((dirOp i).supp f)⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Vec3)) (f := fun x => (f x : ℂ)) (g := Lk k)
    (v := e3 i) (by simp only [hfd]; exact integrable_test_Lk hD k)
    (by
      simp only [fderiv_Lk]
      exact ((integrable_test_Lk hf k).const_mul (-(Complex.I * cp i (k.1, k.2.1)))).congr (Eventually.of_forall fun x => by ring))
    (integrable_test_Lk hf k) (fun x _ => hFs.differentiable (by simp) x) (fun x _ => (contDiff_Lk k).differentiable (by simp) x)
  simp only [hfd, fderiv_Lk] at h
  have h2 : ∫ x, (f x : ℂ) * (-(Complex.I * cp i (k.1, k.2.1)) * Lk k x) = -(Complex.I * cp i (k.1, k.2.1)) * Lf f k := by
    rw [Lf, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [h2] at h
  change ∫ x, (((dirOp i).D f x : ℝ) : ℂ) * Lk k x = _
  linear_combination h

/-- The operation `f - ∂_i² f`. -/
noncomputable def Wop (i : Fin 2) : GenOp where
  D := fun f x => f x - (dirOp i).D ((dirOp i).D f) x
  smooth := fun f hf => hf.sub ((dirOp i).smooth _ ((dirOp i).smooth f hf))
  supp := by
    intro f
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
    by_contra h
    apply hx
    have h2 : x ∉ tsupport ((dirOp i).D ((dirOp i).D f)) := fun h' => h ((dirOp i).supp f ((dirOp i).supp _ h'))
    change f x - (dirOp i).D ((dirOp i).D f) x = 0
    rw [image_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport h2, sub_zero]

lemma GenOp.isTest (O : GenOp) {f : Vec3 → ℝ} (hf : IsTest f) : IsTest (O.D f) :=
  ⟨O.smooth f hf.1, IsCompact.of_isClosed_subset hf.2 (isClosed_tsupport _) (O.supp f)⟩

lemma Lf_W {f : Vec3 → ℝ} (hf : IsTest f) (i : Fin 2) (k : Vec3) :
    Lf ((Wop i).D f) k = ((1 + cp i (k.1, k.2.1) ^ 2 : ℝ) : ℂ) * Lf f k := by
  have h1 := (dirOp i).isTest hf
  have h : Lf ((Wop i).D f) k = Lf f k - Lf ((dirOp i).D ((dirOp i).D f)) k := by
    unfold Lf
    rw [← integral_sub (integrable_test_Lk hf k) (integrable_test_Lk ((dirOp i).isTest h1) k)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ((f x - (dirOp i).D ((dirOp i).D f) x : ℝ) : ℂ) * Lk k x = _
    push_cast
    ring
  rw [h, Lf_dir h1, Lf_dir hf]
  push_cast
  linear_combination -(cp i (k.1, k.2.1) : ℂ) ^ 2 * Lf f k * Complex.I_mul_I

/-- Tests at positive ordered times. -/
structure Ord (f : Fin n → Vec3 → ℝ) : Prop where
  pos : ∀ i, IsPosTest (f i)
  ord : ∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), x.2.2 < y.2.2

lemma Ord.op {f : Fin n → Vec3 → ℝ} (hf : Ord f) (O : GenOp) : Ord fun l => O.D (f l) :=
  ⟨fun i => O.pos (hf.pos i), fun i j hij x hx y hy => hf.ord i j hij x (O.supp _ hx) y (O.supp _ hy)⟩

/-- The bound in one energy. -/
noncomputable def ub (ε s : ℝ) : ℝ := if s ≤ -1 then 0 else Real.exp (-(ε * (s + 1)))

lemma ub_nonneg (ε s : ℝ) : 0 ≤ ub ε s := by unfold ub; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]

lemma Mf_bound {f : Fin n → Vec3 → ℝ} (hf : Ord f) : ∃ (C ε : ℝ), 0 ≤ C ∧ 0 < ε ∧ ∀ k, ‖Mf f k‖ ≤ C * ∏ l, ub ε (sm l k) := by
  let K : Set (EE n) := Set.pi Set.univ fun l => tsupport (f l)
  have hK : IsCompact K := isCompact_univ_pi fun l => (hf.pos l).1.2.isCompact
  let Δ : Fin n → EE n → ℝ := fun l x => (x l).2.2 - bef (fun l => (x l).2.2) l
  have hΔc : ∀ l, Continuous (Δ l) := by
    intro l
    refine Continuous.sub (by fun_prop) ?_
    unfold bef
    split_ifs <;> fun_prop
  have hΔ0 : ∀ l, ∀ x ∈ K, 0 < Δ l x := by
    intro l x hx
    have h1 : ∀ i, x i ∈ tsupport (f i) := fun i => hx i trivial
    change 0 < (x l).2.2 - bef (fun l => (x l).2.2) l
    unfold bef
    split_ifs with h
    · have := hf.ord ⟨l.1 - 1, by omega⟩ l (by rw [Fin.lt_def]; simp; omega) _ (h1 _) _ (h1 l)
      linarith
    · have : 0 < (x l).2.2 := (hf.pos l).2 (h1 l)
      linarith
  choose ε₀ hε₀ hε₀K using fun l => hK.exists_forall_le' (hΔc l).continuousOn (hΔ0 l)
  choose T₀ hT₀ using fun l => hK.exists_bound_of_continuousOn (hΔc l).continuousOn
  obtain ⟨ε, hεl, hε⟩ : ∃ ε, (∀ l, ε < ε₀ l) ∧ 0 < ε := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ l, ε < ε₀ l :=
      eventually_all.mpr fun l => (eventually_lt_nhds (hε₀ l)).filter_mono nhdsWithin_le_nhds
    exact (h1.and self_mem_nhdsWithin).exists
  let T : ℝ := ∑ l, max (T₀ l) 0
  have hT : ∀ l, ∀ x ∈ K, Δ l x ≤ T := by
    intro l x hx
    have h1 := (le_abs_self _).trans (hT₀ l x hx)
    exact (h1.trans (le_max_left _ 0)).trans
      (Finset.single_le_sum (f := fun l => max (T₀ l) 0) (fun l _ => le_max_right _ _) (Finset.mem_univ l))
  let I₀ : ℝ := ∫ x : EE n, ∏ l, |f l (x l)|
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun x => Finset.prod_nonneg fun l _ => abs_nonneg _
  have hint : Integrable fun x : EE n => ∏ l, |f l (x l)| :=
    Integrable.fintype_prod (f := fun l (x : Vec3) => |f l x|) fun l =>
      ((hf.pos l).1.1.continuous.integrable_of_hasCompactSupport (hf.pos l).1.2).abs
  refine ⟨‖cn n‖ * (Real.exp T ^ n * I₀), ε, by positivity, hε, fun k => ?_⟩
  rw [Mf, euclideanMultiplier, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hpt : ∀ x : EE n, ‖∏ l, (((f l (x l) * thc (sm l k) * Real.exp (-(((x l).2.2 - bef (fun l => (x l).2.2) l) * sm l k)) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (((k l).1 * (x l).1 + (k l).2.1 * (x l).2.1 : ℝ) : ℂ))))‖ ≤
      (∏ l, |f l (x l)|) * (Real.exp T ^ n * ∏ l, ub ε (sm l k)) := by
    intro x
    have hR : 0 ≤ (∏ l, |f l (x l)|) * (Real.exp T ^ n * ∏ l, ub ε (sm l k)) :=
      mul_nonneg (Finset.prod_nonneg fun l _ => abs_nonneg _) (mul_nonneg (by positivity) (Finset.prod_nonneg fun l _ => ub_nonneg _ _))
    by_cases hx : ∃ l, f l (x l) = 0
    · obtain ⟨l, hl⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hl]; simp), norm_zero]
      exact hR
    · push Not at hx
      have hxK : x ∈ K := fun l _ => subset_tsupport _ (hx l)
      rw [norm_prod]
      have h1 : (∏ l, |f l (x l)|) * (Real.exp T ^ n * ∏ l, ub ε (sm l k)) = ∏ l, |f l (x l)| * (Real.exp T * ub ε (sm l k)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h1]
      refine Finset.prod_le_prod₀ (fun l _ => norm_nonneg _) fun l _ => ?_
      have h2 : ‖Complex.exp (-(Complex.I * (((k l).1 * (x l).1 + (k l).2.1 * (x l).2.1 : ℝ) : ℂ)))‖ = 1 := by
        rw [show -(Complex.I * (((k l).1 * (x l).1 + (k l).2.1 * (x l).2.1 : ℝ) : ℂ)) =
          ((-((k l).1 * (x l).1 + (k l).2.1 * (x l).2.1) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, h2, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_assoc, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (mul_nonneg (thc_nonneg _) (Real.exp_pos _).le)]
      unfold ub
      split_ifs with hs
      · rw [thc_zero _ hs]; simp
      · refine (mul_le_of_le_one_left (Real.exp_pos _).le (thc_le_one _)).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        have a1 : ε ≤ Δ l x := (hεl l).le.trans (hε₀K l x hxK)
        have a2 : Δ l x ≤ T := hT l x hxK
        have a3 : -1 < sm l k := not_le.mp hs
        change -(Δ l x * sm l k) ≤ T + -(ε * (sm l k + 1))
        nlinarith
  calc _ ≤ ∫ x : EE n, (∏ l, |f l (x l)|) * (Real.exp T ^ n * ∏ l, ub ε (sm l k)) :=
        norm_integral_le_of_norm_le (hint.mul_const _) (Eventually.of_forall hpt)
    _ = _ := by rw [integral_mul_const]; ring

lemma sm_succ (k : EE n) (l : Fin n) : (k l).2.2 = sm l k - if h : l.1 + 1 < n then sm ⟨l.1 + 1, h⟩ k else 0 := by
  unfold sm
  split_ifs with h
  · have : Finset.Ici l = insert l (Finset.Ici (⟨l.1 + 1, h⟩ : Fin n)) := by
      ext x
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      omega
    rw [this, Finset.sum_insert (by simp [Fin.le_def])]
    ring
  · have : Finset.Ici l = {l} := by
      ext x
      simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    rw [this, Finset.sum_singleton, sub_zero]

/-- The change of variables from the energies to their partial sums. -/
noncomputable def sig (n : ℕ) : EE n ≃L[ℝ] EE n :=
  (LinearEquiv.ofInjectiveEndo
    { toFun := fun k l => ((k l).1, (k l).2.1, sm l k)
      map_add' := by intro x y; funext l; simp [sm, Finset.sum_add_distrib]
      map_smul' := by intro c x; funext l; simp [sm, Finset.mul_sum] } (by
    refine (injective_iff_map_eq_zero _).mpr fun k hk => ?_
    have h1 : ∀ l, ((k l).1, (k l).2.1, sm l k) = (0 : Vec3) := fun l => congrFun hk l
    have h2 : ∀ l, sm l k = 0 := fun l => congrArg (fun p : Vec3 => p.2.2) (h1 l)
    funext l
    have h3 := sm_succ k l
    simp only [h2, sub_zero, dite_eq_ite, ite_self] at h3
    have h4 : (k l).1 = 0 := congrArg (fun p : Vec3 => p.1) (h1 l)
    have h5 : (k l).2.1 = 0 := congrArg (fun p : Vec3 => p.2.1) (h1 l)
    exact Prod.ext h4 (Prod.ext h5 h3))).toContinuousLinearEquiv

lemma sig_apply (k : EE n) (l : Fin n) : sig n k l = ((k l).1, (k l).2.1, sm l k) := rfl

lemma integrable_comp_equiv (e : EE n ≃L[ℝ] EE n) {F : EE n → ℝ} (hF : Integrable F) : Integrable fun w => F (e w) := by
  have h1 : (Measure.map e (volume : Measure (EE n))).IsAddHaarMeasure := e.isAddHaarMeasure_map _
  have h2 := Measure.isAddLeftInvariant_eq_smul (Measure.map e (volume : Measure (EE n))) (volume : Measure (EE n))
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have h3 : Integrable F (Measure.map e (volume : Measure (EE n))) := by
    rw [h2]
    exact hF.smul_measure_nnreal
  exact hemb.integrable_map_iff.mp h3

lemma continuous_sm (l : Fin n) : Continuous (sm l : EE n → ℝ) := by unfold sm; fun_prop

lemma continuous_Mf {f : Fin n → Vec3 → ℝ} (hf : Ord f) : Continuous (Mf f) := by
  rw [show Mf f = _ from funext (Mf_eq f)]
  refine (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun l _ =>
    thc_smooth.continuous.comp (continuous_sm l)))).mul (continuous_finsetProd _ fun l _ => ?_)
  exact (continuous_Lf (hf.pos l).1).comp (continuous_apply l)

lemma integrable_ub {ε : ℝ} (hε : 0 < ε) : Integrable (ub ε) := by
  have h : ub ε = (Set.Ioi (-1 : ℝ)).indicator fun s => Real.exp (-ε) * Real.exp (-ε * s) := by
    funext s
    unfold ub
    by_cases hs : s ≤ -1
    · rw [ite_eq_left hs, Set.indicator_of_notMem (by simpa using hs)]
    · rw [ite_eq_right hs, Set.indicator_of_mem (by simpa using hs), ← Real.exp_add]
      congr 1; ring
  rw [h]
  have h1 : IntegrableOn (fun s : ℝ => Real.exp (-ε) * Real.exp (-ε * s)) (Set.Ioi (-1)) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi (a := -ε) (by linarith) (-1)) _
  exact IntegrableOn.integrable_indicator h1 measurableSet_Ioi

/-- **The multipliers are integrable.** -/
lemma integrable_Mf {f : Fin n → Vec3 → ℝ} (hf : Ord f) : Integrable (Mf f) := by
  obtain ⟨C, ε, hC, hε, hb⟩ := Mf_bound ((hf.op (Wop 0)).op (Wop 1))
  let H : Vec3 → ℝ := fun p => (1 + p.1 ^ 2)⁻¹ * ((1 + p.2.1 ^ 2)⁻¹ * ub ε p.2.2)
  have hH : Integrable H := integrable_inv_one_add_sq.mul_prod (integrable_inv_one_add_sq.mul_prod (integrable_ub hε))
  have hF : Integrable fun q : EE n => ∏ l, H (q l) := Integrable.fintype_prod (f := fun _ => H) fun _ => hH
  refine ((integrable_comp_equiv (sig n) hF).const_mul C).mono' (continuous_Mf hf).aestronglyMeasurable
    (Eventually.of_forall fun k => ?_)
  have h1 : Mf (fun l => (Wop 1).D ((Wop 0).D (f l))) k =
      ((∏ l, ((1 + (k l).1 ^ 2) * (1 + (k l).2.1 ^ 2)) : ℝ) : ℂ) * Mf f k := by
    rw [Mf_eq, Mf_eq]
    have : ∀ l, Lf ((Wop 1).D ((Wop 0).D (f l))) (k l) = (((1 + (k l).1 ^ 2) * (1 + (k l).2.1 ^ 2) : ℝ) : ℂ) * Lf (f l) (k l) := by
      intro l
      rw [Lf_W ((Wop 0).isTest (hf.pos l).1), Lf_W (hf.pos l).1]
      simp only [cp]
      push_cast
      ring
    simp only [this, Finset.prod_mul_distrib]
    push_cast
    simp only [Finset.prod_mul_distrib]
    ring
  have h2 := hb k
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
  have hP : 0 < ∏ l, ((1 + (k l).1 ^ 2) * (1 + (k l).2.1 ^ 2)) := Finset.prod_pos fun l _ => by positivity
  rw [abs_of_pos hP] at h2
  have h3 : ∏ l, H (sig n k l) = (∏ l, ((1 + (k l).1 ^ 2) * (1 + (k l).2.1 ^ 2)))⁻¹ * ∏ l, ub ε (sm l k) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [H, sig_apply, mul_inv]
    ring
  rw [h3, ← mul_assoc, mul_comm C, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hP, mul_comm]
  exact h2

/-! ### Translations -/

/-- The unit time vectors of the fields from `l` on. -/
def el (l : Fin n) : EE n := fun i => if l ≤ i then (0, 0, 1) else 0

lemma pr_el (k : EE n) (l : Fin n) : pr k (el l) = sm l k := by
  unfold pr sm el mink
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => l ≤ i)]
  have h1 : ∑ i with ¬ l ≤ i, ((k i).2.2 * (if l ≤ i then ((0, 0, 1) : Vec3) else 0).2.2 -
      (k i).1 * (if l ≤ i then ((0, 0, 1) : Vec3) else 0).1 - (k i).2.1 * (if l ≤ i then ((0, 0, 1) : Vec3) else 0).2.1) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [ite_eq_right (Finset.mem_filter.mp hi).2]
    simp
  rw [h1, add_zero]
  have h2 : (Finset.univ.filter fun i => l ≤ i) = Finset.Ici l := by ext i; simp
  rw [h2]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ite_eq_left (Finset.mem_Ici.mp hi)]
  simp

lemma Mf_translate (f : Fin n → Vec3 → ℝ) (a k : EE n) :
    Mf (fun l => translate (a l) (f l)) k = Mf f k * ∏ l, Lk (k l) (a l) := by
  rw [Mf_eq, Mf_eq]
  simp only [Lf_translate, Finset.prod_mul_distrib]
  ring

lemma tsupport_translate (a : Vec3) {f : Vec3 → ℝ} {x : Vec3} (hx : x ∈ tsupport (translate a f)) : x - a ∈ tsupport f := by
  have h : tsupport (translate a f) ⊆ (fun x => x - a) ⁻¹' tsupport f :=
    closure_minimal (fun y hy => subset_tsupport f hy) ((isClosed_tsupport f).preimage (by fun_prop))
  exact h hx

lemma Ord.translate {f : Fin n → Vec3 → ℝ} (hf : Ord f) {a : EE n} (ha : ∀ l, 0 ≤ (a l).2.2)
    (hm : ∀ i j, i < j → (a i).2.2 ≤ (a j).2.2) : Ord fun l => IsingCompleteness.translate (a l) (f l) := by
  refine ⟨fun l => ⟨⟨(hf.pos l).1.1.comp (contDiff_id.sub contDiff_const), ?_⟩, fun x hx => ?_⟩, fun i j hij x hx y hy => ?_⟩
  · exact (hf.pos l).1.2.comp_homeomorph (Homeomorph.subRight (a l))
  · have h : 0 < (x - a l).2.2 := (hf.pos l).2 (tsupport_translate _ hx)
    have h2 := ha l
    simp only [Prod.snd_sub] at h
    change 0 < x.2.2
    linarith
  · have h := hf.ord i j hij _ (tsupport_translate _ hx) _ (tsupport_translate _ hy)
    simp only [Prod.snd_sub] at h
    linarith [hm i j hij]

/-! ### The induction over the times -/

section induction
variable {S : 𝓢(EE n, ℂ) →L[ℂ] ℂ} {N : ℕ}

/-- The multiplier after the first `r` steps. -/
noncomputable def Mr (N : ℕ) (f : Fin n → Vec3 → ℝ) (r : ℕ) (β : Fin n → ℝ) (k : EE n) : ℂ :=
  Mf f k * ((∏ i with i.1 < r, Qf N (sm i k) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((∑ i, β i * sm i k : ℝ) : ℂ)))

lemma Mf_zero (f : Fin n → Vec3 → ℝ) {k : EE n} {l : Fin n} (h : sm l k ≤ -1) : Mf f k = 0 := by
  rw [Mf_eq, Finset.prod_eq_zero (Finset.mem_univ l) (thc_zero _ h)]
  simp

lemma continuous_Qf (N : ℕ) : Continuous (Qf N) := by unfold Qf; fun_prop

lemma continuous_Mr {f : Fin n → Vec3 → ℝ} (hf : Ord f) (r : ℕ) (β : Fin n → ℝ) : Continuous (Mr N f r β) := by
  unfold Mr
  refine ((continuous_Mf hf).mul (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun l _ =>
    (continuous_Qf N).comp (continuous_sm l)))).mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_sm l)))).neg)

lemma integrable_Mr {f : Fin n → Vec3 → ℝ} (hf : Ord f) (r : ℕ) (β : Fin n → ℝ) : Integrable (Mr N f r β) := by
  refine (integrable_Mf hf).norm.mono' (continuous_Mr hf r β).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  unfold Mr
  have h1 : ‖Complex.exp (-(Complex.I * ((∑ i, β i * sm i k : ℝ) : ℂ)))‖ = 1 := by
    rw [show -(Complex.I * ((∑ i, β i * sm i k : ℝ) : ℂ)) = ((-∑ i, β i * sm i k : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, h1, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : ∃ l, sm l k ≤ -1
  · obtain ⟨l, hl⟩ := h
    rw [Mf_zero f hl]; simp
  · push Not at h
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
    have h2 := h i
    rw [abs_of_pos (Qf_pos N (by linarith))]
    unfold Qf
    have h3 : Real.exp (-(sm i k + 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h4 := Real.exp_pos (-(sm i k + 2))
    exact mul_le_one₀ (pow_le_one₀ (by linarith) (by linarith)) h4.le h3

/-- The functional vanishes after every step. -/
lemma steps (hS : AvN S N) (h0 : ∀ f : Fin n → Vec3 → ℝ, Ord f → ∃ g : 𝓢(EE n, ℂ), (∀ x, g x = ∫ k, Mf f k * ch k x) ∧ S g = 0)
    (r : ℕ) (hr : r ≤ n) : ∀ f : Fin n → Vec3 → ℝ, Ord f → ∀ β : Fin n → ℝ, (∀ i : Fin n, r ≤ i.1 → β i = 0) →
      ∃ g : 𝓢(EE n, ℂ), (∀ x, g x = ∫ k, Mr N f r β k * ch k x) ∧ S g = 0 := by
  induction r with
  | zero =>
    intro f hf β hβ
    obtain ⟨g, hg, hSg⟩ := h0 f hf
    refine ⟨g, fun x => ?_, hSg⟩
    rw [hg]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp [Mr, hβ]
  | succ r ih =>
    intro f hf β hβ
    have hrn : r < n := hr
    let l : Fin n := ⟨r, hrn⟩
    let β' : Fin n → ℝ := Function.update β l 0
    have hβ' : ∀ i : Fin n, r ≤ i.1 → β' i = 0 := by
      intro i hi
      by_cases h : i = l
      · rw [h]; simp [β']
      · have : r + 1 ≤ i.1 := by
          have : i.1 ≠ r := fun h' => h (Fin.ext h')
          omega
        simp only [β', Function.update_of_ne h]
        exact hβ i this
    have hstep := laplace_step (e := el l) (M := Mr N f r β') hS (integrable_Mr hf r β')
      (fun k hk => by rw [pr_el] at hk; unfold Mr; rw [Mf_zero f hk]; simp)
      (fun a ha => by
        have hfa : Ord fun i => IsingCompleteness.translate ((a • el l : EE n) i) (f i) := by
          refine hf.translate (fun i => ?_) fun i j hij => ?_
          · simp only [Pi.smul_apply, el]; split_ifs <;> simp [ha]
          · simp only [Pi.smul_apply, el]
            split_ifs with h1 h2 h2
            · exact le_rfl
            · exact absurd (h1.trans hij.le) h2
            · simp [ha]
            · exact le_rfl
        obtain ⟨g, hg, hSg⟩ := ih (by omega) _ hfa β' hβ'
        refine ⟨g, fun x => ?_, hSg⟩
        rw [hg]
        refine integral_congr_ae (Eventually.of_forall fun k => ?_)
        simp only [Mr, Mf_translate]
        have h1 : ∏ i, Lk (k i) ((a • el l : EE n) i) = Complex.exp (-((a : ℂ) * pr k (el l))) := by
          have h2 : ∀ i, Lk (k i) ((a • el l : EE n) i) = Complex.exp (((-(a * mink (k i) (el l i)) : ℝ) : ℂ)) := by
            intro i
            unfold Lk el mink
            rw [Pi.smul_apply]
            split_ifs
            · simp
            · simp
          simp only [h2]
          rw [← Complex.exp_sum]
          congr 1
          unfold pr
          push_cast
          rw [Finset.sum_neg_distrib, Finset.mul_sum]
        rw [h1]
        ring)
      (β l)
    obtain ⟨G, hG, hSG⟩ := hstep
    refine ⟨G, fun x => ?_, hSG⟩
    rw [hG]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [Mr, pr_el]
    have h1 : (Finset.univ.filter fun i : Fin n => i.1 < r + 1) = insert l (Finset.univ.filter fun i : Fin n => i.1 < r) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, l]
      omega
    have h2 : ∑ i, β i * sm i k = ∑ i, β' i * sm i k + β l * sm l k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), ← Finset.add_sum_erase _ (fun i => β' i * sm i k) (Finset.mem_univ l)]
      have : ∑ i ∈ Finset.univ.erase l, β' i * sm i k = ∑ i ∈ Finset.univ.erase l, β i * sm i k :=
        Finset.sum_congr rfl fun i hi => by simp only [β', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [this]
      simp only [β', Function.update_self]
      ring
    rw [h1, Finset.prod_insert (by simp [l]), h2]
    have h3 : Complex.exp (-(Complex.I * ((∑ i, β' i * sm i k + β l * sm l k : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * ((∑ i, β' i * sm i k : ℝ) : ℂ))) * Complex.exp (-(β l * sm l k * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h3]
    push_cast
    ring

/-- **A good function near every momentum with energies that are not negative.** -/
theorem euclid_good (hS : AvN S N) (h0 : ∀ f : Fin n → Vec3 → ℝ, Ord f → ∃ g : 𝓢(EE n, ℂ), (∀ x, g x = ∫ k, Mf f k * ch k x) ∧ S g = 0)
    {k₀ : EE n} (hk₀ : ∀ l, 0 ≤ sm l k₀) {f : Fin n → Vec3 → ℝ} (hf : Ord f) (hfk : ∀ l, Lf (f l) (k₀ l) ≠ 0) :
    ∃ (g : 𝓢(EE n, ℂ)) (M : EE n → ℂ), Integrable M ∧ Continuous M ∧ M k₀ ≠ 0 ∧ (∀ x, g x = ∫ k, M k * ch k x) ∧
      ∀ c, S (tr c g) = 0 := by
  obtain ⟨g, hg, -⟩ := steps hS h0 n le_rfl f hf 0 fun i _ => rfl
  refine ⟨g, Mr N f n 0, integrable_Mr hf n 0, continuous_Mr hf n 0, ?_, hg, fun c => ?_⟩
  · unfold Mr
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (Complex.exp_ne_zero _)
    · rw [Mf_eq]
      refine mul_ne_zero (mul_ne_zero (cn_ne_zero n) ?_) (Finset.prod_ne_zero_iff.mpr fun l _ => hfk l)
      rw [Complex.ofReal_ne_zero, Finset.prod_ne_zero_iff]
      intro l _
      rw [thc_one _ (by linarith [hk₀ l])]
      exact one_ne_zero
    · rw [Complex.ofReal_ne_zero, Finset.prod_ne_zero_iff]
      exact fun l _ => (Qf_pos N (by linarith [hk₀ l])).ne'
  · let a : EE n := fun i => ((c i).1, (c i).2.1, 0)
    let β : Fin n → ℝ := fun i => -((c i).2.2 - bef (fun i => (c i).2.2) i)
    have hfa : Ord fun i => IsingCompleteness.translate (a i) (f i) := hf.translate (fun i => le_rfl) fun i j _ => le_rfl
    obtain ⟨g', hg', hSg'⟩ := steps hS h0 n le_rfl _ hfa β fun i hi => absurd i.2 (by omega)
    have h1 : tr c g = g' := by
      ext x
      change g (x - c) = g' x
      rw [hg, hg']
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only [Mr, Mf_translate]
      have h2 : ch k (x - c) = ch k x * Complex.exp (Complex.I * ((pr k c : ℝ) : ℂ)) := by
        have := ch_sub_smul k x c 1
        rwa [one_smul, one_mul] at this
      have h3 : ∏ i, Lk (k i) (a i) = Complex.exp (-(Complex.I * ((∑ i, ((k i).1 * (c i).1 + (k i).2.1 * (c i).2.1) : ℝ) : ℂ))) := by
        have h4 : ∀ i, Lk (k i) (a i) = Complex.exp (-(Complex.I * (((k i).1 * (c i).1 + (k i).2.1 * (c i).2.1 : ℝ) : ℂ))) := by
          intro i
          simp [Lk, a]
        simp only [h4]
        rw [← Complex.exp_sum]
        congr 1
        rw [Finset.sum_neg_distrib]
        push_cast
        rw [Finset.mul_sum]
      have h5 : ∑ i, β i * sm i k = -∑ i, (c i).2.2 * (k i).2.2 := by
        rw [← abel_sum (fun i => (c i).2.2) fun i => (k i).2.2, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [β, sm]; ring
      have h6 : pr k c = ∑ i, (c i).2.2 * (k i).2.2 - ∑ i, ((k i).1 * (c i).1 + (k i).2.1 * (c i).2.1) := by
        rw [pr, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [mink]; ring
      rw [h2, h3, h5, h6]
      have h7 : Complex.exp (Complex.I * ((∑ i, (c i).2.2 * (k i).2.2 - ∑ i, ((k i).1 * (c i).1 + (k i).2.1 * (c i).2.1) : ℝ) : ℂ)) =
          Complex.exp (-(Complex.I * ((∑ i, ((k i).1 * (c i).1 + (k i).2.1 * (c i).2.1) : ℝ) : ℂ))) *
            Complex.exp (-(Complex.I * ((-∑ i, (c i).2.2 * (k i).2.2 : ℝ) : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [h7]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
      ring
    rw [h1]
    exact hSg'

end induction

end multiplier

end IsingCompleteness.Span
