-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitMerge
public import IsingCompleteness.Slow.SplitBounds

/-!
# The weights as functions of the configurations: distances, merging, and uniform bounds of the derivatives
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- **The condition on the strength of the noise.** The condition `far` of `FarH` is about the partitions that have a positive weight for the noise `Z.σ`. The propagation estimate for the velocities uses all partitions that are `Graf.Relevant`, and it needs a convex function that is strict in their
directions: `R` with the noise `(n + 1) Z.σ`, `n` the largest number of clusters. This function merges points at the distance `c ε / 2`. -/
def NoiseFits (Z : Cut) (m Y c : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ (n n' : ℕ) (π : Fin n → Fin n') (E : Fin n → ℝ) (k : Fin n → Graf.V2) (E' : Fin n' → ℝ) (k' : Fin n' → Graf.V2), Function.Surjective π →
  (∀ i, m / 2 ≤ E i) → ∑ i, E i ≤ 2 * Y → Graf.Merged π E k E' k' → (∀ i j, π i = π j → ‖Graf.pos E k i - Graf.pos E k j‖ ≤ c / 2 * ε) →
    Graf.R Z.θ ε (((⌈2 * Y / m⌉₊ : ℝ) + 1) * Z.σ) E k = Graf.R Z.θ ε (((⌈2 * Y / m⌉₊ : ℝ) + 1) * Z.σ) E' k'

/-- The distances of the points for a partition of positive weight, and the condition on the noise. -/
structure FarH (Z : Cut) (m Y c C : ℝ) : Prop where
  m_pos : 0 < m
  Y_ge : m ≤ Y
  c_pos : 0 < c
  c_le : c ≤ 1
  C_ge : 1 ≤ C
  far : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℝ) (l : ι → Pt) (a : Graf.Part ι), 0 < r → (∀ i, m / 2 ≤ (l i).1) → ∑ i, (l i).1 ≤ 2 * Y → Z.wt r l a ≠ 0 →
    ∀ i j, (Graf.Same a i j → ‖(l i).2.2 - (l j).2.2‖ ≤ C * r) ∧ (¬ Graf.Same a i j → c * r ≤ ‖(l i).2.2 - (l j).2.2‖)
  noise : NoiseFits Z m Y c

/-- The configurations with a little more room. -/
def Adm (m Y : ℝ) {ι : Type} [Fintype ι] (l : ι → Pt) : Prop := (∀ i, m / 2 < (l i).1 ∧ ‖(l i).2.1‖ < 2 * (l i).1) ∧ ∑ i, (l i).1 < 2 * Y

theorem Room.adm {m Y : ℝ} (hm : 0 < m) (hY : m ≤ Y) {n : ℕ} {l : Fin n → Pt} (h : Room m Y (1 / 6) l) : Adm m Y l := by
  refine ⟨fun i => ?_, by have := h.2; linarith⟩
  have h1 := h.1 i
  constructor
  · linarith [h1.1]
  · have : 0 < (l i).1 := by linarith [h1.1]
    linarith [h1.2]

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m Y c C : ℝ} {Z : Cut}

omit [DecidableEq ι] in
theorem Adm.pos {l : ι → Pt} (h : Adm m Y l) (hm : 0 < m) (i : ι) : 0 < (l i).1 := by linarith [(h.1 i).1]

omit [DecidableEq ι] in
theorem Adm.le {l : ι → Pt} (h : Adm m Y l) (hm : 0 < m) (i : ι) : (l i).1 ≤ 2 * Y :=
  (Finset.single_le_sum (f := fun i => (l i).1) (fun j _ => (h.pos hm j).le) (Finset.mem_univ i)).trans h.2.le

omit [DecidableEq ι] in
theorem isOpen_adm : IsOpen {l : ι → Pt | Adm m Y l} := by
  have h : {l : ι → Pt | Adm m Y l} = (⋂ i, {l : ι → Pt | m / 2 < (l i).1} ∩ {l : ι → Pt | ‖(l i).2.1‖ < 2 * (l i).1}) ∩ {l : ι → Pt | ∑ i, (l i).1 < 2 * Y} := by
    ext l; simp [Adm]
  rw [h]
  refine (isOpen_iInter_of_finite fun i => ?_).inter (isOpen_lt (by fun_prop) (by fun_prop))
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

omit [DecidableEq ι] [DecidableEq κ] in
theorem Adm.comp {l : κ → Pt} (h : Adm m Y l) (hm : 0 < m) {ρ : ι → κ} (hρ : Function.Injective ρ) : Adm m Y fun i => l (ρ i) := by
  classical
  refine ⟨fun i => h.1 (ρ i), lt_of_le_of_lt ?_ h.2⟩
  rw [← Finset.sum_image (f := fun j => (l j).1) (s := Finset.univ) (g := ρ) hρ.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => (h.pos hm j).le

omit [DecidableEq ι] in
theorem Adm.card_le {l : ι → Pt} (h : Adm m Y l) (hm : 0 < m) : Fintype.card ι ≤ ⌊4 * Y / m⌋₊ := by
  apply Nat.le_floor
  have h1 : (Fintype.card ι : ℝ) * (m / 2) ≤ ∑ i, (l i).1 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.card_nsmul_le_sum _ _ _ fun i _ => (h.1 i).1.le
  rw [le_div_iff₀ hm]
  linarith [h.2]

omit [DecidableEq ι] in
theorem isOpen_posE : IsOpen {x : (ι → ℝ) × (ι → Graf.V2) | ∀ c, 0 < x.1 c} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)

theorem wt_contDiffAt (Z : Cut) {r : ℝ} (hr : 0 < r) (a : Graf.Part ι) {l : ι → Pt} (hl : ∀ i, 0 < (l i).1) : ContDiffAt ℝ (⊤ : ℕ∞) (fun l => Z.wt r l a) l := by
  have h1 := (Graf.weight_smooth Z.θ r Z.σ hr Z.σ_pos a).contDiffAt (x := (fun c => (l c).1, fun c => (l c).1 • (l c).2.2)) (isOpen_posE.mem_nhds hl)
  exact h1.comp (f := fun l : ι → Pt => (fun c => (l c).1, fun c => (l c).1 • (l c).2.2)) l (by fun_prop)

theorem wt_nonneg (Z : Cut) (r : ℝ) (l : ι → Pt) (a : Graf.Part ι) : 0 ≤ Z.wt r l a := Graf.weight_nonneg _ _ _ _ _ _

theorem wt_sum (Z : Cut) {r : ℝ} (hr : 0 < r) (l : ι → Pt) : ∑ a, Z.wt r l a = 1 := Graf.weight_sum _ _ _ hr Z.σ_pos _ _

/-- The bounds of the distances hold in the closure of the set where the weight is positive. -/
theorem FarH.closed (h : FarH Z m Y c C) {r : ℝ} (hr : 0 < r) {l : ι → Pt} (hl : Adm m Y l) {a : Graf.Part ι} (ha : ∃ᶠ l' in nhds l, Z.wt r l' a ≠ 0) (i j : ι) :
    (Graf.Same a i j → ‖(l i).2.2 - (l j).2.2‖ ≤ C * r) ∧ (¬ Graf.Same a i j → c * r ≤ ‖(l i).2.2 - (l j).2.2‖) := by
  have hc : Continuous fun l : ι → Pt => ‖(l i).2.2 - (l j).2.2‖ := by fun_prop
  have h1 : ∀ᶠ l' in nhds l, Adm m Y l' := isOpen_adm.mem_nhds hl
  have h2 := fun l' (h' : Adm m Y l') (h0 : Z.wt r l' a ≠ 0) => h.far ι r l' a hr (fun i => (h'.1 i).1.le) h'.2.le h0 i j
  constructor
  · intro hs
    by_contra hlt
    obtain ⟨l', ⟨h3, h4⟩, h5⟩ := ((ha.and_eventually h1).and_eventually (hc.continuousAt.eventually (lt_mem_nhds (not_le.1 hlt)))).exists
    exact absurd ((h2 l' h4 h3).1 hs) (not_le.2 h5)
  · intro hs
    by_contra hlt
    obtain ⟨l', ⟨h3, h4⟩, h5⟩ := ((ha.and_eventually h1).and_eventually (hc.continuousAt.eventually (gt_mem_nhds (not_le.1 hlt)))).exists
    exact absurd ((h2 l' h4 h3).2 hs) (not_le.2 h5)

/-- A partition that separates two close points has the weight zero. -/
theorem FarH.wt_eq_zero (h : FarH Z m Y c C) {r : ℝ} (hr : 0 < r) {l : ι → Pt} (hl : Adm m Y l) {a : Graf.Part ι} {i j : ι} (hij : ‖(l i).2.2 - (l j).2.2‖ ≤ c * r) (hs : ¬ Graf.Same a i j) :
    Z.wt r l a = 0 := by
  by_contra h0
  have hcr : 0 < c * r := mul_pos h.c_pos hr
  have hne : i ≠ j := fun e => hs (e ▸ Graf.Same.refl a i)
  let g : ℝ → ι → Pt := fun s => Function.update l i ((l i).1, (l i).2.1, (l i).2.2 + s • ((l j).2.2 - (l i).2.2))
  have g0 : g 0 = l := by simp [g]
  have gc : Continuous g := by fun_prop
  have h1 : ∀ᶠ s in nhds (0 : ℝ), Adm m Y (g s) := gc.continuousAt.eventually (by rw [g0]; exact isOpen_adm.mem_nhds hl)
  have h2 : ∀ᶠ s in nhds (0 : ℝ), Z.wt r (g s) a ≠ 0 := by
    have hc : ContinuousAt (fun l => Z.wt r l a) (g 0) := by rw [g0]; exact (wt_contDiffAt Z hr a fun i => hl.pos h.m_pos i).continuousAt
    exact (hc.comp gc.continuousAt).eventually_ne (by simpa [g0] using h0)
  have h3 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), Adm m Y (g s) ∧ Z.wt r (g s) a ≠ 0 := (h1.and h2).filter_mono nhdsWithin_le_nhds
  have h4 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨s, ⟨h5, h6⟩, h7, h8⟩ := (h3.and h4).exists
  have h9 := (h.far ι r (g s) a hr (fun i => (h5.1 i).1.le) h5.2.le h6 i j).2 hs
  have e : ((g s) i).2.2 - ((g s) j).2.2 = (1 - s) • ((l i).2.2 - (l j).2.2) := by
    simp only [g, Function.update_self, Function.update_of_ne hne.symm]
    module
  rw [e, norm_smul, Real.norm_of_nonneg (by linarith)] at h9
  nlinarith [norm_nonneg ((l i).2.2 - (l j).2.2)]

/-- The points with the same image under `ρ` are replaced by their sum. -/
def MergedL (ρ : ι → κ) (l : ι → Pt) (l' : κ → Pt) : Prop :=
  ∀ j, (l' j).1 = ∑ c with ρ c = j, (l c).1 ∧ (l' j).2.1 = ∑ c with ρ c = j, (l c).2.1 ∧ (l' j).1 • (l' j).2.2 = ∑ c with ρ c = j, (l c).1 • (l c).2.2

/-- No partition of positive weight separates points with the same image. -/
def NoCut (Z : Cut) (r : ℝ) (ρ : ι → κ) (l : ι → Pt) : Prop := ∀ a, Z.wt r l a ≠ 0 → ∀ x y, ρ x = ρ y → Graf.Same a x y

omit [Fintype κ] [DecidableEq κ] in
theorem FarH.noCut (h : FarH Z m Y c C) {r : ℝ} (hr : 0 < r) {ρ : ι → κ} {l : ι → Pt} (hl : Adm m Y l) (hd : ∀ x y, ρ x = ρ y → ‖(l x).2.2 - (l y).2.2‖ ≤ c * r) : NoCut Z r ρ l :=
  fun _ ha x y hxy => by_contra fun hs => ha (h.wt_eq_zero hr hl (hd x y hxy) hs)

omit [Fintype κ] [DecidableEq κ] in
theorem noCut_of_injective {r : ℝ} {ρ : ι → κ} (hρ : Function.Injective ρ) (l : ι → Pt) : NoCut Z r ρ l := fun a _ x y hxy => by
  obtain rfl := hρ hxy
  exact Graf.Same.refl a x

theorem wt_pullback {r : ℝ} (hr : 0 < r) {ρ : ι → κ} (hρ : Function.Surjective ρ) {l : ι → Pt} {l' : κ → Pt} (hM : MergedL ρ l l') (H : NoCut Z r ρ l) (b : Graf.Part κ) :
    Z.wt r l (Graf.pullback ρ b) = Z.wt r l' b :=
  Graf.weight_pullback Z.θ r Z.σ hr Z.σ_pos hρ ⟨fun j => (hM j).1, fun j => (hM j).2.2⟩ (fun a ha => Graf.exists_pullback hρ a (H a ha)) b

theorem amp_pullback {r : ℝ} (hr : 0 < r) {ρ : ι → κ} (hρ : Function.Surjective ρ) {l : ι → Pt} {l' : κ → Pt} (hM : MergedL ρ l l') (H : NoCut Z r ρ l) (b : Graf.Part κ) :
    Z.amp r l (Graf.pullback ρ b) = Z.amp r l' b := by
  unfold Cut.amp
  rw [wt_pullback hr hρ hM H, Graf.sum_pullback hρ (fun a => Z.wt r l a ^ 2) fun a ha => Graf.exists_pullback hρ a (H a fun h0 => ha (by simp [h0]))]
  simp only [wt_pullback hr hρ hM H]

theorem one_merge {r : ℝ} (hr : 0 < r) {ρ : ι → κ} (hρ : Function.Surjective ρ) {l : ι → Pt} {l' : κ → Pt} (hM : MergedL ρ l l') (H : NoCut Z r ρ l) : Z.one r l = Z.one r l' := by
  unfold Cut.one
  rw [← wt_pullback hr hρ hM H, Graf.pullback_kerPart]

omit [DecidableEq ι] [Fintype κ] in
theorem velC_merge {ρ : ι → κ} {l : ι → Pt} {l' : κ → Pt} (hM : MergedL ρ l l') (D : Finset κ) : velC l (Graf.pre ρ D) = velC l' D := by
  unfold velC
  rw [Graf.sum_pre, Graf.sum_pre, Finset.sum_congr rfl fun d _ => ((hM d).1).symm, Finset.sum_congr rfl fun d _ => ((hM d).2.1).symm]

theorem kin_merge {r : ℝ} (hr : 0 < r) {ρ : ι → κ} (hρ : Function.Surjective ρ) {l : ι → Pt} {l' : κ → Pt} (hM : MergedL ρ l l') (H : NoCut Z r ρ l) : Z.kin r l = Z.kin r l' := by
  unfold Cut.kin
  have hu : (Finset.univ : Finset ι) = Graf.pre ρ (Finset.univ : Finset κ) := by ext x; simp [Graf.mem_pre]
  rw [Graf.sum_pullback hρ _ fun a ha => Graf.exists_pullback hρ a (H a (left_ne_zero_of_mul ha))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [wt_pullback hr hρ hM H, Graf.sum_parts_pullback hρ, hu]
  congr 1
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [velC_merge hM, velC_merge hM, Graf.sum_pre, Finset.sum_congr rfl fun d _ => ((hM d).1).symm]

omit [DecidableEq ι] in
theorem centre_merge {ρ : ι → κ} {l : ι → Pt} {l' : κ → Pt} (hM : MergedL ρ l l') : centre l = centre l' := by
  classical
  have h1 : ∑ c, (l c).1 = ∑ d, (l' d).1 := by
    rw [← Finset.sum_fiberwise Finset.univ ρ]; exact Finset.sum_congr rfl fun d _ => ((hM d).1).symm
  have h2 : ∑ c, (l c).1 • (l c).2.2 = ∑ d, (l' d).1 • (l' d).2.2 := by
    rw [← Finset.sum_fiberwise Finset.univ ρ]; exact Finset.sum_congr rfl fun d _ => ((hM d).2.2).symm
  unfold centre
  rw [h1, h2]

theorem amp_sq_sum (Z : Cut) {r : ℝ} (hr : 0 < r) (l : ι → Pt) : ∑ a, Z.amp r l a ^ 2 = 1 := by
  have h0 : 0 < ∑ b, Z.wt r l b ^ 2 := by
    obtain ⟨a, _, ha⟩ : ∃ a ∈ Finset.univ, Z.wt r l a ≠ 0 := by
      by_contra! h
      have := wt_sum Z hr l
      rw [Finset.sum_congr rfl h] at this
      simp at this
    exact Finset.sum_pos' (fun b _ => sq_nonneg _) ⟨a, Finset.mem_univ a, by positivity⟩
  unfold Cut.amp
  simp only [div_pow, Real.sq_sqrt h0.le]
  rw [← Finset.sum_div, div_self h0.ne']

theorem wt_ne_zero_of_amp {r : ℝ} {l : ι → Pt} {a : Graf.Part ι} (h : Z.amp r l a ≠ 0) : Z.wt r l a ≠ 0 := fun h0 => h (by simp [Cut.amp, h0])

end

end IsingCompleteness
