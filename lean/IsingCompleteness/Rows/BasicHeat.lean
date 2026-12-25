-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import IsingCompleteness.Rows.BasicProj
public import IsingCompleteness.Proofs.LocaltraceRP

/-!
# The shifts of the copies and the heat operators
-/

@[expose] public section

namespace IsingCompleteness.RowsAux
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Symmetries of the lattice in every copy -/

section act
variable {ι : Type}

/-- A symmetry of the lattice in every copy. -/
def act (θ : ι → Site ≃ Site) (σ : ι → Spins) : ι → Spins := fun i x => σ i (θ i x)

lemma shiftTime_eq (s : ι → ℕ) : shiftTime s = act fun i => Localtrace.shiftSite (0, 0, (s i : ℤ)) := by
  funext σ i x
  exact congrArg (σ i) (Prod.ext (by simp [Localtrace.shiftSite]) (Prod.ext (by simp [Localtrace.shiftSite]) (by simp [Localtrace.shiftSite])))

lemma shiftSpace_eq (b : ι → ℤ × ℤ) : shiftSpace b = act fun i => Localtrace.shiftSite ((b i).1, (b i).2, 0) := by
  funext σ i x
  exact congrArg (σ i) (Prod.ext (by simp [Localtrace.shiftSite]) (Prod.ext (by simp [Localtrace.shiftSite])
    (by simp [Localtrace.shiftSite])))

lemma comap_act_le (θ : ι → Site ≃ Site) {A B : Set (ι × Site)} (h : ∀ z ∈ A, (z.1, θ z.1 z.2) ∈ B) :
    (copyAlg A).comap (act θ) ≤ copyAlg B := by
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup₂_le fun z hz => le_iSup₂_of_le (z.1, θ z.1 z.2) (h z hz) le_rfl

lemma comap_act (θ : ι → Site ≃ Site) (A B : Set (ι × Site)) (h : ∀ z, z ∈ A ↔ (z.1, θ z.1 z.2) ∈ B) :
    (copyAlg A).comap (act θ) = copyAlg B := by
  refine le_antisymm (comap_act_le θ fun z hz => (h z).1 hz) (iSup₂_le fun z hz => ?_)
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  have h1 : (z.1, (θ z.1).symm z.2) ∈ A := (h _).2 (by simpa using hz)
  refine le_iSup₂_of_le _ h1 (le_of_eq ?_)
  congr 1
  funext σ
  simp [act]

variable [Fintype ι] (S : ScalingSequence) (k : ℕ)

lemma mp_act (θ : ι → Site ≃ Site) (h : ∀ i x y, Adj (θ i x) (θ i y) ↔ Adj x y) : MeasurePreserving (act θ) (S.lawN ι k) (S.lawN ι k) :=
  measurePreserving_pi _ _ fun i => Localtrace.bulk_symm (θ i) (h i) (S.β_mem k).1.le (S.bulk k)

lemma adj_shift (e x y : Site) : Adj (Localtrace.shiftSite e x) (Localtrace.shiftSite e y) ↔ Adj x y := by
  simp [Localtrace.shiftSite, Adj]

lemma adj_refl (x y : Site) : Adj (Localtrace.reflSite x) (Localtrace.reflSite y) ↔ Adj x y := by
  have : -x.2.2 - -y.2.2 = -(x.2.2 - y.2.2) := by ring
  simp only [Localtrace.reflSite, Equiv.coe_fn_mk, Adj, this, abs_neg]

lemma mp_time (s : ι → ℕ) : MeasurePreserving (shiftTime s) (S.lawN ι k) (S.lawN ι k) := by
  rw [shiftTime_eq]; exact mp_act S k _ fun i => adj_shift _

lemma mp_space (b : ι → ℤ × ℤ) : MeasurePreserving (shiftSpace b) (S.lawN ι k) (S.lawN ι k) := by
  rw [shiftSpace_eq]; exact mp_act S k _ fun i => adj_shift _

/-! ### The operators -/

variable {S k}

lemma compL2_apply {g : (ι → Spins) → ι → Spins} (h : MeasurePreserving g (S.lawN ι k) (S.lawN ι k)) (f : S.L2 ι k) :
    S.compL2 k g f = Lp.compMeasurePreserving g h f := by
  unfold ScalingSequence.compL2
  rw [dif_pos h]
  rfl

lemma compL2_ae {g : (ι → Spins) → ι → Spins} (h : MeasurePreserving g (S.lawN ι k) (S.lawN ι k)) (f : S.L2 ι k) :
    S.compL2 k g f =ᵐ[S.lawN ι k] f ∘ g := by
  rw [compL2_apply h]; exact Lp.coeFn_compMeasurePreserving f h

lemma compL2_comp {g g' : (ι → Spins) → ι → Spins} (h : MeasurePreserving g (S.lawN ι k) (S.lawN ι k))
    (h' : MeasurePreserving g' (S.lawN ι k) (S.lawN ι k)) (f : S.L2 ι k) : S.compL2 k g (S.compL2 k g' f) = S.compL2 k (g' ∘ g) f := by
  rw [compL2_apply h, compL2_apply h', compL2_apply (h'.comp h), Lp.compMeasurePreserving_comp_apply f h' h]

lemma compL2_id (f : S.L2 ι k) : S.compL2 k (fun σ => σ) f = f :=
  (compL2_apply (g := fun σ => σ) (MeasurePreserving.id _) f).trans (Lp.compMeasurePreserving_id_apply f)

lemma compL2_inner {g : (ι → Spins) → ι → Spins} (h : MeasurePreserving g (S.lawN ι k) (S.lawN ι k)) (a b : S.L2 ι k) :
    ⟪S.compL2 k g a, S.compL2 k g b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [compL2_apply h, compL2_apply h]
  exact (Lp.compMeasurePreservingₗᵢ ℂ g h).inner_map_map a b

lemma compL2_norm {g : (ι → Spins) → ι → Spins} (h : MeasurePreserving g (S.lawN ι k) (S.lawN ι k)) (a : S.L2 ι k) :
    ‖S.compL2 k g a‖ = ‖a‖ := by
  rw [compL2_apply h]; exact Lp.norm_compMeasurePreserving a h

lemma compL2_mem {g : (ι → Spins) → ι → Spins} (h : MeasurePreserving g (S.lawN ι k) (S.lawN ι k)) {A B : Set (ι × Site)}
    (hAB : (copyAlg A).comap g ≤ copyAlg B) {a : S.L2 ι k} (ha : a ∈ lpMeas ℂ ℂ (copyAlg A) 2 (S.lawN ι k)) :
    S.compL2 k g a ∈ lpMeas ℂ ℂ (copyAlg B) 2 (S.lawN ι k) := by
  rw [compL2_apply h, ← (cE_eq_iff (copyAlg_le A) a).2 ha, cE_compMP h (copyAlg_le A) (hAB.trans (copyAlg_le B))]
  exact lpMeas_mono hAB (cE_mem _ _)

lemma cE_congr {Ω : Type*} {m m' m0 : MeasurableSpace Ω} {μ : Measure Ω} (h : m = m') (hm : m ≤ m0) (hm' : m' ≤ m0) (f : Lp ℂ 2 μ) :
    cE μ hm f = cE μ hm' f := by
  subst h; rfl

/-- Conditional expectations under a map that preserves the law. -/
lemma compL2_cE {g : (ι → Spins) → ι → Spins} (h : MeasurePreserving g (S.lawN ι k) (S.lawN ι k)) {A B : Set (ι × Site)}
    (hAB : (copyAlg A).comap g = copyAlg B) (f : S.L2 ι k) :
    S.compL2 k g (cE (S.lawN ι k) (copyAlg_le A) f) = cE (S.lawN ι k) (copyAlg_le B) (S.compL2 k g f) := by
  rw [compL2_apply h, compL2_apply h, cE_compMP h (copyAlg_le A) (hAB.le.trans (copyAlg_le B))]
  exact cE_congr hAB _ _ _

/-- Two maps that agree on the sites `A` do the same to a function of the spins of `A`. -/
lemma compL2_congr {g g' : (ι → Spins) → ι → Spins} (h : MeasurePreserving g (S.lawN ι k) (S.lawN ι k))
    (h' : MeasurePreserving g' (S.lawN ι k) (S.lawN ι k)) {A : Set (ι × Site)} (hA : ∀ σ, ∀ z ∈ A, g σ z.1 z.2 = g' σ z.1 z.2) {a : S.L2 ι k}
    (ha : a ∈ lpMeas ℂ ℂ (copyAlg A) 2 (S.lawN ι k)) : S.compL2 k g a = S.compL2 k g' a := by
  refine pats_induction (S.lawN ι k) (p := fun a => S.compL2 k g a = S.compL2 k g' a) (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
    (fun u v hu hv => by rw [map_add, map_add, hu, hv]) (fun c u hu => by rw [map_smul, map_smul, hu]) (fun F hF η => ?_) ha
  refine Lp.ext ?_
  have e : ∀ σ, (pat F η).indicator (fun _ => (1 : ℂ)) (g σ) = (pat F η).indicator (fun _ => (1 : ℂ)) (g' σ) := fun σ => by
    have hiff : g σ ∈ pat F η ↔ g' σ ∈ pat F η := forall₂_congr fun z hz => by rw [hA σ z (hF (Finset.mem_coe.2 hz))]
    by_cases hm : g σ ∈ pat F η
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.1 hm)]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.2 hm)]
  filter_upwards [compL2_ae h (pv (S.lawN ι k) F η), compL2_ae h' (pv (S.lawN ι k) F η), h.quasiMeasurePreserving.ae (pv_ae (S.lawN ι k) F η),
    h'.quasiMeasurePreserving.ae (pv_ae (S.lawN ι k) F η)] with σ a1 a2 a3 a4
  rw [a1, a2, Function.comp_apply, Function.comp_apply, a3, a4, e σ]

lemma onRow_univ (R : ℕ) : onRow R (Set.univ : Set (ι × Plane)) = rowS ι := by
  ext z; simp [onRow, rowS]

lemma EB_univ (f : S.L2 ι k) : S.EB k (Set.univ : Set (ι × Plane)) f = cE (S.lawN ι k) (copyAlg_le (rowS ι)) f :=
  congrArg (fun A => cE (S.lawN ι k) (copyAlg_le A) f) (onRow_univ (S.R k))

lemma heatN_apply (s : ι → ℕ) (f : S.L2 ι k) :
    S.heatN k s f = cE (S.lawN ι k) (copyAlg_le (rowS ι)) (S.compL2 k (shiftTime s) (cE (S.lawN ι k) (copyAlg_le (rowS ι)) f)) := by
  rw [← EB_univ, ← EB_univ]; rfl

lemma heatN_zero : S.heatN k (fun _ : ι => 0) = S.EB k (Set.univ : Set (ι × Plane)) := by
  ext1 f
  have h : shiftTime (fun _ : ι => 0) = fun σ => σ := by funext σ i x; simp [shiftTime]
  rw [heatN_apply, h, compL2_id, EB_univ]
  exact (cE_eq_iff _ _).2 (cE_mem _ _)

lemma heatN_norm (s : ι → ℕ) : ‖S.heatN k s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  have h1 : ∀ u : S.L2 ι k, ‖cE (S.lawN ι k) (copyAlg_le (rowS ι)) u‖ ≤ ‖u‖ := fun u =>
    (ContinuousLinearMap.le_of_opNorm_le _ (cE_norm _) u).trans (by rw [one_mul])
  rw [heatN_apply, one_mul]
  refine (h1 _).trans ?_
  rw [compL2_norm (mp_time S k s)]
  exact h1 f

/-- The past and the future of the row. -/
lemma shiftTime_future (s : ι → ℕ) {a : S.L2 ι k} (ha : a ∈ lpMeas ℂ ℂ (copyAlg (rowS ι)) 2 (S.lawN ι k)) :
    S.compL2 k (shiftTime s) a ∈ lpMeas ℂ ℂ (copyAlg {z : ι × Site | 0 ≤ z.2.2.2}) 2 (S.lawN ι k) := by
  refine compL2_mem (mp_time S k s) ?_ ha
  rw [shiftTime_eq]
  refine comap_act_le _ fun z hz => ?_
  have hz' : z.2.2.2 = 0 := hz
  simp [Localtrace.shiftSite, hz']

/-- **The semigroup.** -/
lemma heatN_add {C ν d₀ : ℝ} (hν : 0 < ν) (hR : 0 < S.R k) (hB : ∀ d : ℝ, d₀ ≤ d → S.PinsBulk k d C ν) (s t : ι → ℕ) :
    (S.heatN k s).comp (S.heatN k t) = S.heatN k (s + t) := by
  refine ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun g => ?_
  set E := cE (S.lawN ι k) (copyAlg_le (rowS ι)) with hE
  have hEE : ∀ u, E (E u) = E u := fun u => (cE_eq_iff _ _).2 (cE_mem _ _)
  rw [ContinuousLinearMap.comp_apply, heatN_apply, heatN_apply, heatN_apply, ← hE, hEE, ← cE_inner, ← cE_inner, ← hE]
  -- the row at time zero, seen from the time `s`
  let θ : ι → Site ≃ Site := fun i => Localtrace.shiftSite (0, 0, -(s i : ℤ))
  have hθ := mp_act S k θ fun i => adj_shift _
  have h1 : E g = S.compL2 k (shiftTime s) (S.compL2 k (act θ) (E g)) := by
    rw [compL2_comp (mp_time S k s) hθ]
    have : act θ ∘ shiftTime s = fun σ => σ := by
      funext σ i x; simp [act, shiftTime, θ, Localtrace.shiftSite]
    rw [this, compL2_id]
  have h2 : S.compL2 k (shiftTime s) (S.compL2 k (shiftTime t) (E f)) = S.compL2 k (shiftTime (s + t)) (E f) := by
    rw [compL2_comp (mp_time S k s) (mp_time S k t)]
    congr 2
    funext σ i x
    simp [shiftTime, add_assoc, add_comm (t i : ℤ)]
  rw [← h2, h1, compL2_inner (mp_time S k s), compL2_inner (mp_time S k s)]
  refine markov_inner hν hR hB (compL2_mem hθ (comap_act_le _ fun z hz => ?_) (cE_mem _ _)) (shiftTime_future t (cE_mem _ _))
  have hz' : z.2.2.2 = 0 := hz
  simp [θ, Localtrace.shiftSite, hz']

/-- **Reversibility.** -/
lemma shift_symm (s : ι → ℕ) {a b : S.L2 ι k} (ha : a ∈ lpMeas ℂ ℂ (copyAlg (rowS ι)) 2 (S.lawN ι k))
    (hb : b ∈ lpMeas ℂ ℂ (copyAlg (rowS ι)) 2 (S.lawN ι k)) : ⟪S.compL2 k (shiftTime s) a, b⟫_ℂ = ⟪a, S.compL2 k (shiftTime s) b⟫_ℂ := by
  let θ : ι → Site ≃ Site := fun i => Localtrace.reflSite.trans (Localtrace.shiftSite (0, 0, (s i : ℤ)))
  have hθ := mp_act S k θ fun i x y => (adj_shift _ _ _).trans (adj_refl x y)
  rw [← compL2_inner hθ, compL2_comp hθ (mp_time S k s)]
  congr 1
  · rw [compL2_congr ((mp_time S k s).comp hθ) (MeasurePreserving.id _) (fun σ z hz => ?_) ha]
    · exact compL2_id a
    · have hz' : z.2.2.2 = 0 := hz
      have hz2 : (z.2.1, z.2.2.1, 0) = z.2 := Prod.ext rfl (Prod.ext rfl hz'.symm)
      simp [act, shiftTime, θ, Localtrace.shiftSite, Localtrace.reflSite, hz', hz2]
  · refine compL2_congr hθ (mp_time S k s) (fun σ z hz => ?_) hb
    have hz' : z.2.2.2 = 0 := hz
    simp [act, shiftTime, θ, Localtrace.shiftSite, Localtrace.reflSite, hz']

lemma heatN_symm (s : ι → ℕ) (f g : S.L2 ι k) : ⟪S.heatN k s f, g⟫_ℂ = ⟪f, S.heatN k s g⟫_ℂ := by
  rw [heatN_apply, heatN_apply, cE_inner, shift_symm s (cE_mem _ _) (cE_mem _ _), cE_inner]

lemma heatN_one (s : ι → ℕ) : S.heatN k s (S.oneN ι k) = S.oneN ι k := by
  have h1 : S.oneN ι k ∈ lpMeas ℂ ℂ (copyAlg (∅ : Set (ι × Site))) 2 (S.lawN ι k) := by
    rw [oneN_eq_pv]; exact pv_mem _ (by simp) _
  have h2 : cE (S.lawN ι k) (copyAlg_le (rowS ι)) (S.oneN ι k) = S.oneN ι k :=
    (cE_eq_iff _ _).2 (lpMeas_mono (copyAlg_mono (Set.empty_subset _)) h1)
  rw [heatN_apply, h2, compL2_congr (mp_time S k s) (MeasurePreserving.id _) (fun σ z hz => absurd hz (Set.notMem_empty z)) h1]
  exact (congrArg _ (compL2_id _)).trans h2

/-! ### Translations -/

/-- A translation carries the functions of the region `B` to the functions of the region `B + b / R`. -/
lemma moveN_EB (hR : 0 < S.R k) (b : ι → ℤ × ℤ) (B : Set (ι × Plane)) : (S.moveN k b).comp (S.EB k B) =
    (S.EB k {x | (x.1, x.2 - (((b x.1).1 : ℝ) / S.R k, ((b x.1).2 : ℝ) / S.R k)) ∈ B}).comp (S.moveN k b) := by
  ext1 f
  set B' : Set (ι × Plane) := {x | (x.1, x.2 - (((b x.1).1 : ℝ) / S.R k, ((b x.1).2 : ℝ) / S.R k)) ∈ B} with hB'
  have hR' : (S.R k : ℝ) ≠ 0 := (Nat.cast_pos.2 hR).ne'
  have h1 : (copyAlg (onRow (S.R k) B)).comap (shiftSpace b) = copyAlg (onRow (S.R k) B') := by
    rw [shiftSpace_eq]
    refine comap_act _ _ _ fun z => ?_
    simp only [onRow, hB', Set.mem_setOf_eq, Localtrace.shiftSite, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk_sub_mk]
    refine and_congr_right fun _ => ?_
    have e1 : (((z.2.1 + (b z.1).1 : ℤ) : ℝ) / S.R k - ((b z.1).1 : ℝ) / S.R k) = (z.2.1 : ℝ) / S.R k := by push_cast; ring
    have e2 : (((z.2.2.1 + (b z.1).2 : ℤ) : ℝ) / S.R k - ((b z.1).2 : ℝ) / S.R k) = (z.2.2.1 : ℝ) / S.R k := by push_cast; ring
    rw [e1, e2]
  change S.compL2 k (shiftSpace b) (cE (S.lawN ι k) (copyAlg_le (onRow (S.R k) B)) f) =
    cE (S.lawN ι k) (copyAlg_le (onRow (S.R k) B')) (S.compL2 k (shiftSpace b) f)
  exact compL2_cE (mp_space S k b) h1 f

lemma moveN_heat (hR : 0 < S.R k) (b : ι → ℤ × ℤ) (s : ι → ℕ) :
    (S.moveN k b).comp (S.heatN k s) = (S.heatN k s).comp (S.moveN k b) := by
  have h1 : ∀ u : S.L2 ι k, S.moveN k b (S.EB k Set.univ u) = S.EB k Set.univ (S.moveN k b u) := fun u => by
    have h2 := congrArg (fun A : S.L2 ι k →L[ℂ] S.L2 ι k => A u) (moveN_EB hR b Set.univ)
    simpa using h2
  ext1 f
  change S.moveN k b (S.EB k Set.univ (S.compL2 k (shiftTime s) (S.EB k Set.univ f))) =
    S.EB k Set.univ (S.compL2 k (shiftTime s) (S.EB k Set.univ (S.moveN k b f)))
  rw [h1, ← h1 f]
  congr 1
  unfold ScalingSequence.moveN
  rw [compL2_comp (mp_space S k b) (mp_time S k s), compL2_comp (mp_time S k s) (mp_space S k b)]
  congr 2

lemma moveN_add (b c : ι → ℤ × ℤ) : (S.moveN k b).comp (S.moveN k c) = S.moveN k (b + c) := by
  ext1 f
  change S.compL2 k (shiftSpace b) (S.compL2 k (shiftSpace c) f) = S.compL2 k (shiftSpace (b + c)) f
  rw [compL2_comp (mp_space S k b) (mp_space S k c)]
  congr 2
  funext σ i x
  simp [shiftSpace, add_assoc, add_comm, add_left_comm]

end act

end IsingCompleteness.RowsAux
