-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.SpanGriffiths

/-!
# Local vectors are multilinear and depend differentiably on their tests
-/

@[expose] public section

namespace IsingCompleteness.Span
open scoped BigOperators InnerProductSpace BoundedContinuousFunction Topology
open MeasureTheory Filter

/-- Smooth cutoffs: one on a compact set, with compact support in an open set. -/
lemma exists_bump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ b : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧ (∀ x, 0 ≤ b x ∧ b x ≤ 1) ∧
      ∀ x ∈ K, b x = 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨b, hb, hr, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (Metric.isOpen_thickening (δ := δ) (E := K)) hK.isClosed (Metric.self_subset_thickening hδ K)
  have hts : tsupport b ⊆ Metric.cthickening δ K := by
    rw [tsupport, hs]
    exact Metric.closure_thickening_subset_cthickening δ K
  refine ⟨b, hb, ?_, hts.trans hδU, fun x => ?_, fun x hx => (h1 x).1 hx⟩
  · exact IsCompact.of_isClosed_subset (hK.cthickening) (isClosed_tsupport b) hts
  · exact hr (Set.mem_range_self x)

section slot
variable (S : ScalingSequence)

lemma field_linear (k : ℕ) (hk : 0 < S.R k) {f g : Vec3 → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (a b : ℝ) (σ : Spins) :
    S.field k (fun x => a * f x + b * g x) σ = a * S.field k f σ + b * S.field k g σ := by
  classical
  let s := (finite_sites S k hk hf).toFinset ∪ (finite_sites S k hk hg).toFinset
  have h1 : (Function.support fun i : Site => f (pt S k i)) ⊆ s := by
    simp only [s, Finset.coe_union, Set.Finite.coe_toFinset]; exact Set.subset_union_left
  have h2 : (Function.support fun i : Site => g (pt S k i)) ⊆ s := by
    simp only [s, Finset.coe_union, Set.Finite.coe_toFinset]; exact Set.subset_union_right
  have h3 : (Function.support fun i : Site => (fun x => a * f x + b * g x) (pt S k i)) ⊆ s := by
    intro i hi
    by_contra h
    have hf0 : f (pt S k i) = 0 := by by_contra h'; exact h (h1 h')
    have hg0 : g (pt S k i) = 0 := by by_contra h'; exact h (h2 h')
    apply hi
    change a * f (pt S k i) + b * g (pt S k i) = 0
    rw [hf0, hg0]; ring
  rw [field_eq_sum S k s h1, field_eq_sum S k s h2, field_eq_sum S k s h3, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma integrable_fields (k : ℕ) (hk : 0 < S.R k) {ι : Type*} [Fintype ι] (u : ι → Vec3 → ℝ)
    (hu : ∀ l, HasCompactSupport (u l)) : Integrable (fun σ => ∏ l, S.field k (u l) σ) (S.μ k) := by
  classical
  let s : Finset Site := Finset.univ.biUnion fun l => (finite_sites S k hk (hu l)).toFinset
  have hs : ∀ l, (Function.support fun i : Site => u l (pt S k i)) ⊆ s := by
    intro l x hx
    simp only [s, Finset.coe_biUnion, Set.mem_iUnion]
    exact ⟨l, by simp, by simpa using hx⟩
  have h1 : (fun σ => ∏ l, S.field k (u l) σ) = fun σ => ∑ i ∈ Fintype.piFinset fun _ : ι => s,
      (∏ l, (S.fieldScale k)⁻¹ * u l (pt S k (i l))) * ∏ l, spin (σ (i l)) := by
    funext σ
    simp_rw [field_eq_sum S k s (hs _) σ]
    rw [Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.prod_mul_distrib]
  rw [h1]
  exact integrable_finsetSum _ fun i _ => (integrable_spins S k i).const_mul _

/-- Moments are linear in each test. -/
lemma moment_linear (k : ℕ) (hk : 0 < S.R k) {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → Vec3 → ℝ)
    (hu : ∀ l, HasCompactSupport (u l)) (l₀ : ι) {f g : Vec3 → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (a b : ℝ) :
    ∫ σ, ∏ l, S.field k (Function.update u l₀ (fun x => a * f x + b * g x) l) σ ∂(S.μ k) =
      a * ∫ σ, ∏ l, S.field k (Function.update u l₀ f l) σ ∂(S.μ k) +
      b * ∫ σ, ∏ l, S.field k (Function.update u l₀ g l) σ ∂(S.μ k) := by
  have hup : ∀ w : Vec3 → ℝ, HasCompactSupport w → ∀ l, HasCompactSupport (Function.update u l₀ w l) := by
    intro w hw l
    by_cases h : l = l₀
    · subst h; simpa using hw
    · simpa [h] using hu l
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_fields S k hk _ (hup f hf)).const_mul a) ((integrable_fields S k hk _ (hup g hg)).const_mul b)]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have key : ∀ w : Vec3 → ℝ, ∏ l, S.field k (Function.update u l₀ w l) σ =
      S.field k w σ * ∏ l ∈ Finset.univ.erase l₀, S.field k (u l) σ := by
    intro w
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun l hl => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  simp only [key]
  rw [field_linear S k hk hf hg]
  ring

end slot

section multilinear
variable {S : ScalingSequence} (T : ScalingLimit S)

lemma posTest_linear {f g : Vec3 → ℝ} (hf : IsPosTest f) (hg : IsPosTest g) (a b : ℝ) :
    IsPosTest fun x => a * f x + b * g x := by
  have hs : tsupport (fun x => a * f x + b * g x) ⊆ tsupport f ∪ tsupport g := by
    refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport f).union (isClosed_tsupport g))
    by_contra h
    rw [Set.mem_union, not_or] at h
    apply hx
    change a * f x + b * g x = 0
    rw [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2]
    ring
  refine ⟨⟨(contDiff_const.mul hf.1.1).add (contDiff_const.mul hg.1.1), ?_⟩, hs.trans (Set.union_subset hf.2 hg.2)⟩
  exact IsCompact.of_isClosed_subset (hf.1.2.isCompact.union hg.1.2.isCompact) (isClosed_tsupport _) hs

lemma isPosTest_update {n : ℕ} {f : Fin n → Vec3 → ℝ} (hf : ∀ i, IsPosTest (f i)) (l : Fin n) {w : Vec3 → ℝ}
    (hw : IsPosTest w) : ∀ i, IsPosTest (Function.update f l w i) := by
  intro i
  by_cases h : i = l
  · subst h; simpa using hw
  · simpa [h] using hf i

/-- Local vectors are linear in each test. -/
lemma vec_linear (n : ℕ) (f : Fin n → Vec3 → ℝ) (hf : ∀ i, IsPosTest (f i)) (l : Fin n) {u w : Vec3 → ℝ}
    (hu : IsPosTest u) (hw : IsPosTest w) (a b : ℝ) :
    vec T n (Function.update f l fun x => a * u x + b * w x) =
      (a : ℂ) • vec T n (Function.update f l u) + (b : ℂ) • vec T n (Function.update f l w) := by
  set Ψ := vec T n (Function.update f l fun x => a * u x + b * w x) -
    ((a : ℂ) • vec T n (Function.update f l u) + (b : ℂ) • vec T n (Function.update f l w)) with hΨ
  have hup := fun v (hv : IsPosTest v) => isPosTest_update hf l hv
  have hsum : ∀ (g : Fin n → Vec3 → ℝ) (v : Vec3 → ℝ),
      (Sum.elim (fun i x => g i (reflectTime x)) (Function.update f l v) : Fin n ⊕ Fin n → Vec3 → ℝ) =
        Function.update (Sum.elim (fun i x => g i (reflectTime x)) f) (Sum.inr l) v := by
    intro g v
    rw [Sum.update_elim_inr]
  have h0 : ∀ (g : Fin n → Vec3 → ℝ), (∀ i, IsPosTest (g i)) → ⟪vec T n g, Ψ⟫_ℂ = 0 := by
    intro g hg
    have h1 := vec_inner T n n g _ hg (hup _ (posTest_linear hu hw a b))
    have h2 := vec_inner T n n g _ hg (hup _ hu)
    have h3 := vec_inner T n n g _ hg (hup _ hw)
    have h4 := (h2.const_mul (a : ℂ)).add (h3.const_mul (b : ℂ))
    have h5 := tendsto_nhds_unique (h1.congr' (by
      filter_upwards [T.R_tendsto.eventually_gt_atTop 0] with k hk
      have := moment_linear S k hk (Sum.elim (fun i x => g i (reflectTime x)) f) (by
        rintro (i | i)
        · exact hasCompactSupport_reflect (hg i).1.2
        · exact (hf i).1.2) (Sum.inr l) hu.1.2 hw.1.2 a b
      rw [hsum, hsum, hsum, this]
      push_cast
      rfl)) h4
    rw [hΨ, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, h5, sub_self]
  have h6 : ⟪Ψ, Ψ⟫_ℂ = 0 := by
    conv_lhs => rw [hΨ]
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, h0 _ (hup _ (posTest_linear hu hw a b)),
      h0 _ (hup _ hu), h0 _ (hup _ hw)]
    simp
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h6)

/-- The smooth functions with support in `K`, with the supremum norm. -/
def TSsub (K : Set Vec3) : Submodule ℝ (Vec3 →ᵇ ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f ∧ tsupport f ⊆ K}
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, (tsupport_add _ _).trans (Set.union_subset hf.2 hg.2)⟩
  zero_mem' := ⟨contDiff_const, by simp [tsupport]⟩
  smul_mem' := by
    intro c f hf
    exact ⟨contDiff_const.mul hf.1, (tsupport_smul_subset_right (fun _ => c) f).trans hf.2⟩

/-- The space `TSsub K` as a type of its own. -/
def TS (K : Set Vec3) : Type := ↥(TSsub K)

noncomputable instance (K : Set Vec3) : NormedAddCommGroup (TS K) := inferInstanceAs (NormedAddCommGroup ↥(TSsub K))
noncomputable instance (K : Set Vec3) : NormedSpace ℝ (TS K) := inferInstanceAs (NormedSpace ℝ ↥(TSsub K))

lemma TS.norm_le {K : Set Vec3} (f : TS K) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |f.1 x| ≤ C) : ‖f‖ ≤ C := by
  change ‖(f.1 : Vec3 →ᵇ ℝ)‖ ≤ C
  exact (BoundedContinuousFunction.norm_le hC).mpr h

lemma TS.le_norm {K : Set Vec3} (f : TS K) (x : Vec3) : |f.1 x| ≤ ‖f‖ := by
  change _ ≤ ‖(f.1 : Vec3 →ᵇ ℝ)‖
  exact f.1.norm_coe_le_norm x

lemma TS.pos {K : Set Vec3} (hK : IsCompact K) (hpos : K ⊆ {x | 0 < x.2.2}) (f : TS K) :
    IsPosTest (f.1 : Vec3 → ℝ) :=
  ⟨⟨f.2.1, IsCompact.of_isClosed_subset hK (isClosed_tsupport _) f.2.2⟩, f.2.2.trans hpos⟩

/-- The local vectors as a multilinear map. -/
noncomputable def vecMulti {n : ℕ} (K : Fin n → Set Vec3) (hK : ∀ l, IsCompact (K l))
    (hpos : ∀ l, K l ⊆ {x | 0 < x.2.2}) : MultilinearMap ℝ (fun l => TS (K l)) T.H where
  toFun f := vec T n fun l => (f l).1
  map_update_add' := by
    intro inst f l u w
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    have h := vec_linear T n (fun l => ((f l).1 : Vec3 → ℝ)) (fun l => TS.pos (hK l) (hpos l) (f l)) l
      (TS.pos (hK l) (hpos l) u) (TS.pos (hK l) (hpos l) w) 1 1
    have e : ∀ v : TS (K l), (fun i => (((Function.update f l v) i).1 : Vec3 → ℝ)) =
        Function.update (fun l => ((f l).1 : Vec3 → ℝ)) l (v.1 : Vec3 → ℝ) := by
      intro v
      funext i
      by_cases hi : i = l
      · subst hi; simp
      · simp [hi]
    rw [e, e, e]
    simp only [one_mul, Complex.ofReal_one, one_smul] at h
    exact h
  map_update_smul' := by
    intro inst f l c u
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    have h := vec_linear T n (fun l => ((f l).1 : Vec3 → ℝ)) (fun l => TS.pos (hK l) (hpos l) (f l)) l
      (TS.pos (hK l) (hpos l) u) (TS.pos (hK l) (hpos l) u) c 0
    have e : ∀ v : TS (K l), (fun i => (((Function.update f l v) i).1 : Vec3 → ℝ)) =
        Function.update (fun l => ((f l).1 : Vec3 → ℝ)) l (v.1 : Vec3 → ℝ) := by
      intro v
      funext i
      by_cases hi : i = l
      · subst hi; simp
      · simp [hi]
    rw [e, e]
    simp only [zero_mul, add_zero, Complex.ofReal_zero, zero_smul] at h
    rw [← Complex.coe_smul c]
    exact h

lemma vecMulti_bound {n : ℕ} (K : Fin n → Set Vec3) (hK : ∀ l, IsCompact (K l))
    (hpos : ∀ l, K l ⊆ {x | 0 < x.2.2}) : ∃ C : ℝ, ∀ f, ‖vecMulti T K hK hpos f‖ ≤ C * ∏ l, ‖f l‖ := by
  have hopen : IsOpen {x : Vec3 | 0 < x.2.2} := isOpen_lt continuous_const (by fun_prop)
  choose b hb hbc hbs hb01 hb1 using fun l => exists_bump (hK l) hopen (hpos l)
  let B : ∀ l, TS (tsupport (b l)) := fun l =>
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (b l) (hb l).continuous 1 fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb01 l x).1]; exact (hb01 l x).2, hb l, subset_rfl⟩
  have hbK : ∀ l, IsCompact (tsupport (b l)) := fun l => (hbc l).isCompact
  refine ⟨‖vecMulti T _ hbK hbs B‖, fun f => ?_⟩
  have h1 : ‖vecMulti T K hK hpos f‖ ≤ ‖vecMulti T _ hbK hbs fun l => ‖f l‖ • B l‖ := by
    refine vec_norm_le T n _ _ (fun l => TS.pos (hK l) (hpos l) (f l)) (fun l => TS.pos (hbK l) (hbs l) _) ?_
    intro l x
    change |(f l).1 x| ≤ ‖f l‖ * b l x
    by_cases hx : x ∈ K l
    · rw [hb1 l x hx, mul_one]
      exact TS.le_norm (f l) x
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx ((f l).2.2 h)), abs_zero]
      exact mul_nonneg (norm_nonneg (f l)) (hb01 l x).1
  rw [MultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ ∏ l, ‖f l‖ from Finset.prod_nonneg fun l _ => norm_nonneg (f l)), mul_comm] at h1
  exact h1

/-- A smooth curve of tests with supports in one compact set is differentiable for the supremum norm. -/
lemma hasDerivAt_curve {K : Set Vec3} (hK : IsCompact K) {F : ℝ → Vec3 → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × Vec3 => F q.1 q.2) (α₀ : ℝ)
    (hs : ∀ᶠ α in 𝓝 α₀, tsupport (F α) ⊆ K) :
    ∃ (c : ℝ → TS K) (d : TS K), HasDerivAt c d α₀ ∧ (∀ᶠ α in 𝓝 α₀, ((c α).1 : Vec3 → ℝ) = F α) ∧
      (d.1 : Vec3 → ℝ) = fun x => deriv (fun α => F α x) α₀ := by
  classical
  have hsm : ∀ α, ContDiff ℝ (⊤ : ℕ∞) (F α) := fun α => hF.comp (contDiff_prodMk_right α)
  have hd : ∀ α x, HasDerivAt (fun α => F α x) (fderiv ℝ (fun q : ℝ × Vec3 => F q.1 q.2) (α, x) (1, 0)) α := by
    intro α x
    have h1 := (hF.differentiable (by simp) (α, x)).hasFDerivAt
    exact h1.comp_hasDerivAt α ((hasDerivAt_id α).prodMk (hasDerivAt_const α x))
  have hD : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × Vec3 => fderiv ℝ (fun q : ℝ × Vec3 => F q.1 q.2) q (1, 0) :=
    (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  set D : ℝ → Vec3 → ℝ := fun α x => fderiv ℝ (fun q : ℝ × Vec3 => F q.1 q.2) (α, x) (1, 0) with hDdef
  have mkbd : ∀ f : Vec3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → tsupport f ⊆ K → ∃ C, ∀ x, ‖f x‖ ≤ C := fun f hf hfs =>
    hf.continuous.bounded_above_of_compact_support (IsCompact.of_isClosed_subset hK (isClosed_tsupport _) hfs)
  let mk : ∀ f : Vec3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → tsupport f ⊆ K → TS K := fun f hf hfs =>
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous _ (mkbd f hf hfs).choose_spec, hf, hfs⟩
  have hsd : tsupport (D α₀) ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    by_contra h
    apply hx
    have h1 : (fun α => F α x) =ᶠ[𝓝 α₀] fun _ => 0 := by
      filter_upwards [hs] with α hα
      exact image_eq_zero_of_notMem_tsupport fun h' => h (hα h')
    exact (hd α₀ x).unique ((hasDerivAt_const α₀ (0 : ℝ)).congr_of_eventuallyEq h1)
  let c : ℝ → TS K := fun α => if h : tsupport (F α) ⊆ K then mk (F α) (hsm α) h else 0
  have hc : ∀ α, tsupport (F α) ⊆ K → ((c α).1 : Vec3 → ℝ) = F α := by
    intro α h
    simp only [c, dite_eq_left h]
    rfl
  refine ⟨c, mk (D α₀) (hD.comp (contDiff_prodMk_right α₀)) hsd, ?_, ?_, ?_⟩
  · refine hasDerivAt_iff_isLittleO.mpr ?_
    refine Asymptotics.isLittleO_iff.mpr ?_
    intro ε hε
    have hunif : ∀ᶠ α in 𝓝 α₀, ∀ x ∈ K, |D α x - D α₀ x| < ε := by
      refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
      have hcont : Continuous fun z : ℝ × Vec3 => |D z.1 z.2 - D α₀ z.2| :=
        ((hD.continuous).sub (hD.continuous.comp (by fun_prop : Continuous fun z : ℝ × Vec3 => (α₀, z.2)))).abs
      have h0 : |D α₀ x - D α₀ x| < ε := by simpa using hε
      exact (hcont.tendsto (α₀, x)).eventually_lt_const h0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hunif.and hs)
    filter_upwards [Metric.ball_mem_nhds α₀ hδ] with α hα
    have hα0 : α₀ ∈ Metric.ball α₀ δ := Metric.mem_ball_self hδ
    refine TS.norm_le _ (by positivity) fun x => ?_
    change ‖(c α).1 x - (c α₀).1 x - (α - α₀) * D α₀ x‖ ≤ _
    rw [hc α (hball α hα).2, hc α₀ (hball α₀ hα0).2]
    by_cases hx : x ∈ K
    · have h := (convex_ball α₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => F s x - s * D α₀ x) (f' := fun s => D s x - D α₀ x) (C := ε)
        (fun s _ => ((hd s x).sub (by simpa using (hasDerivAt_id s).mul_const (D α₀ x))).hasDerivWithinAt)
        (fun s hs' => ((hball s hs').1 x hx).le) hα0 hα
      convert h using 2
      ring
    · have hz : ∀ s ∈ Metric.ball α₀ δ, F s x = 0 := fun s hs' =>
        image_eq_zero_of_notMem_tsupport fun h' => hx ((hball s hs').2 h')
      have hzd : D α₀ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hsd h')
      rw [hz α hα, hz α₀ hα0, hzd]
      simp only [sub_zero, mul_zero, norm_zero]
      positivity
  · filter_upwards [hs] with α hα using hc α hα
  · funext x
    exact ((hd α₀ x).deriv).symm

/-- **Local vectors depend differentiably on their tests.** -/
theorem hasDerivAt_vec {n : ℕ} (K : Fin n → Set Vec3) (hK : ∀ l, IsCompact (K l))
    (hpos : ∀ l, K l ⊆ {x | 0 < x.2.2}) (F : Fin n → ℝ → Vec3 → ℝ)
    (hF : ∀ l, ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × Vec3 => F l q.1 q.2) (α₀ : ℝ)
    (hs : ∀ l, ∀ᶠ α in 𝓝 α₀, tsupport (F l α) ⊆ K l) :
    HasDerivAt (fun α => vec T n fun l => F l α)
      (∑ l, vec T n (Function.update (fun l => F l α₀) l fun x => deriv (fun α => F l α x) α₀)) α₀ := by
  choose c d hcd hc hd using fun l => hasDerivAt_curve (hK l) (hF l) α₀ (hs l)
  obtain ⟨C, hC⟩ := vecMulti_bound T K hK hpos
  let L := (vecMulti T K hK hpos).mkContinuous C hC
  have h1 : HasDerivAt (fun α l => c l α) d α₀ := hasDerivAt_pi.mpr hcd
  have h2 := (L.hasFDerivAt (fun l => c l α₀)).comp_hasDerivAt α₀ h1
  have hc0 : ∀ l, ((c l α₀).1 : Vec3 → ℝ) = F l α₀ := fun l => (hc l).self_of_nhds
  have e : L.linearDeriv (fun l => c l α₀) d =
      ∑ l, vec T n (Function.update (fun l => F l α₀) l fun x => deriv (fun α => F l α x) α₀) := by
    rw [ContinuousMultilinearMap.linearDeriv_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    change vec T n (fun i => ((Function.update (fun l => c l α₀) l (d l) i).1 : Vec3 → ℝ)) = _
    congr 1
    funext i
    by_cases hi : i = l
    · subst hi
      simp only [Function.update_self]
      exact hd i
    · simp only [Function.update_of_ne hi]
      exact hc0 i
  rw [e] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [eventually_all.mpr hc] with α hα
  change vec T n _ = vec T n fun l => ((c l α).1 : Vec3 → ℝ)
  congr 1
  funext l
  exact (hα l).symm

end multilinear

end IsingCompleteness.Span
