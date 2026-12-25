-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsDefs
public import IsingCompleteness.Velocity.LimitsCB

/-!
# The motion of the velocities of a configuration

In the variables `x = position / t` the free motion is `x ↦ (1 - h) x + h p / E`. `adv h` is this map for all points of a configuration.
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators
open Set Filter

/-- The velocities after a step: `x ↦ (1 - h) x + h p / E`. -/
noncomputable def adv (h : ℝ) {n : ℕ} (l : Fin n → Pt) : Fin n → Pt := fun c => ((l c).1, (l c).2.1, (1 - h) • (l c).2.2 + (h * (l c).1⁻¹) • (l c).2.1)

/-- The configurations with a little room in the energies. -/
def RS (P : CalcParam) (n : ℕ) : Set (Fin n → Pt) := {l | Room P.m P.Y (1 / 6) l}

section
variable {P : CalcParam} {n n' : ℕ}

theorem rs_pos {l : Fin n → Pt} (hl : l ∈ RS P n) (c : Fin n) : 0 < (l c).1 := by
  have h1 := (hl.1 c).1
  have := P.m_pos
  nlinarith

theorem rs_low {l : Fin n → Pt} (hl : l ∈ RS P n) (c : Fin n) : 5 / 6 * P.m < (l c).1 := by
  have h1 := (hl.1 c).1
  linarith

theorem rs_mom {l : Fin n → Pt} (hl : l ∈ RS P n) (c : Fin n) : ‖(l c).2.1‖ < 7 / 6 * (l c).1 := by
  have h1 := (hl.1 c).2
  linarith

theorem rs_le {l : Fin n → Pt} (hl : l ∈ RS P n) (c : Fin n) : (l c).1 < 7 / 6 * P.Y := by
  have h1 : (l c).1 ≤ ∑ c, (l c).1 := Finset.single_le_sum (f := fun c => (l c).1) (fun c _ => (rs_pos hl c).le) (Finset.mem_univ c)
  have h2 := hl.2
  linarith

/-- The number of points is bounded. -/
theorem rs_card {l : Fin n → Pt} (hl : l ∈ RS P n) : (n : ℝ) ≤ 2 * P.Y / P.m := by
  have hm := P.m_pos
  have h1 : (n : ℝ) * (5 / 6 * P.m) ≤ ∑ c, (l c).1 := by
    calc (n : ℝ) * (5 / 6 * P.m) = ∑ _c : Fin n, 5 / 6 * P.m := by simp
      _ ≤ _ := Finset.sum_le_sum fun c _ => (rs_low hl c).le
  have h2 := hl.2
  have hY : 0 < P.Y := hm.trans_le P.Y_large
  rw [le_div_iff₀ hm]
  nlinarith

/-- The largest number of points. -/
noncomputable def nmax (P : CalcParam) : ℕ := ⌈2 * P.Y / P.m⌉₊

theorem rs_card' {l : Fin n → Pt} (hl : l ∈ RS P n) : n ≤ nmax P := by
  exact_mod_cast (rs_card hl).trans (Nat.le_ceil _)

theorem rs_open : IsOpen (RS P n) := by
  have h1 : RS P n = (⋂ c, {l : Fin n → Pt | (1 - 1 / 6) * P.m < (l c).1} ∩ {l | ‖(l c).2.1‖ < (1 + 1 / 6) * (l c).1}) ∩ {l | ∑ c, (l c).1 < (1 + 1 / 6) * P.Y} := by
    ext l
    simp only [RS, Room, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [h1]
  refine IsOpen.inter (isOpen_iInter_of_finite fun c => IsOpen.inter ?_ ?_) ?_
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · exact isOpen_lt (by fun_prop) (by fun_prop)

theorem adv_mem_iff {h : ℝ} {l : Fin n → Pt} : adv h l ∈ RS P n ↔ l ∈ RS P n := Iff.rfl

theorem adv_zero (l : Fin n → Pt) : adv 0 l = l := by
  funext c
  simp [adv]

theorem adv_adv (s r : ℝ) (l : Fin n → Pt) : adv s (adv r l) = adv (r + s - r * s) l := by
  funext c
  simp only [adv]
  congr 2
  module

theorem adv_perm (h : ℝ) (l : Fin n → Pt) (π : Fin n' → Fin n) : adv h (l ∘ π) = adv h l ∘ π := rfl

/-- The energies are positive. -/
def OS (n : ℕ) : Set (Fin n → Pt) := {l | ∀ c, 0 < (l c).1}

theorem os_open : IsOpen (OS n) := by
  have h1 : OS n = ⋂ c, {l : Fin n → Pt | 0 < (l c).1} := by
    ext l
    simp [OS]
  rw [h1]
  exact isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)

theorem rs_sub_os : RS P n ⊆ OS n := fun _ hl c => rs_pos hl c

theorem adv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin n → Pt) => adv z.1 z.2) (univ ×ˢ OS n) := by
  refine contDiffOn_pi.2 fun c => ?_
  have h0 : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ × (Fin n → Pt) => z.2 c := by fun_prop
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ × (Fin n → Pt) => (z.2 c).1 := h0.fst
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ × (Fin n → Pt) => (z.2 c).2.1 := h0.snd.fst
  have h3 : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ × (Fin n → Pt) => (z.2 c).2.2 := h0.snd.snd
  have h4 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin n → Pt) => (z.2 c).1⁻¹) (univ ×ˢ OS n) := h1.contDiffOn.inv fun z hz => (hz.2 c).ne'
  exact h1.contDiffOn.prodMk (h2.contDiffOn.prodMk (((contDiff_const.sub contDiff_fst).smul h3).contDiffOn.add ((contDiff_fst.contDiffOn.mul h4).smul h2.contDiffOn)))

theorem adv_hasDerivAt (l : Fin n → Pt) (r : ℝ) (c : Fin n) : HasDerivAt (fun h => (adv h l c).2.2) (((l c).1⁻¹) • (l c).2.1 - (l c).2.2) r := by
  have h1 : HasDerivAt (fun h : ℝ => (1 - h) • (l c).2.2) ((-1 : ℝ) • (l c).2.2) r := ((hasDerivAt_id r).const_sub 1).smul_const _
  have h2 : HasDerivAt (fun h : ℝ => (h * (l c).1⁻¹) • (l c).2.1) ((1 * (l c).1⁻¹) • (l c).2.1) r := ((hasDerivAt_id r).mul_const _).smul_const _
  have h3 : (-1 : ℝ) • (l c).2.2 + (1 * (l c).1⁻¹) • (l c).2.1 = ((l c).1⁻¹) • (l c).2.1 - (l c).2.2 := by module
  rw [← h3]
  exact h1.fun_add h2

theorem adv_continuous (l : Fin n → Pt) (c : Fin n) : Continuous fun h => (adv h l c).2.2 :=
  continuous_iff_continuousAt.2 fun r => (adv_hasDerivAt l r c).continuousAt

/-- The velocity of a point is at most `7/6`. -/
theorem rs_vel {l : Fin n → Pt} (hl : l ∈ RS P n) (c : Fin n) : ‖(l c).1⁻¹ • (l c).2.1‖ ≤ 7 / 6 := by
  have h1 := rs_pos hl c
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le, inv_mul_le_iff₀ h1]
  linarith [rs_mom hl c]

theorem adv_norm_ge {l : Fin n → Pt} (hl : l ∈ RS P n) (c : Fin n) {h : ℝ} (h0 : |h| ≤ 1) : (1 - h) * ‖(l c).2.2‖ - 7 / 6 ≤ ‖(adv h l c).2.2‖ := by
  have h1 : (adv h l c).2.2 = (1 - h) • (l c).2.2 + h • ((l c).1⁻¹ • (l c).2.1) := by simp only [adv, smul_smul]
  rw [h1]
  have h2 := norm_sub_le ((1 - h) • (l c).2.2 + h • ((l c).1⁻¹ • (l c).2.1)) (h • ((l c).1⁻¹ • (l c).2.1))
  rw [add_sub_cancel_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  have h3 : |h| * ‖(l c).1⁻¹ • (l c).2.1‖ ≤ 1 * (7 / 6) := mul_le_mul h0 (rs_vel hl c) (norm_nonneg _) zero_le_one
  have h4 : (1 - h) * ‖(l c).2.2‖ ≤ |1 - h| * ‖(l c).2.2‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  linarith

/-- The differences of the positions change by a factor and by at most `3 h`. -/
theorem adv_diff {l : Fin n → Pt} (hl : l ∈ RS P n) (c c' : Fin n) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ‖(adv h l c).2.2 - (adv h l c').2.2‖ ≤ ‖(l c).2.2 - (l c').2.2‖ + 3 * h ∧ (1 - h) * ‖(l c).2.2 - (l c').2.2‖ - 3 * h ≤ ‖(adv h l c).2.2 - (adv h l c').2.2‖ := by
  set d := (l c).2.2 - (l c').2.2 with hd
  set e := (l c).1⁻¹ • (l c).2.1 - (l c').1⁻¹ • (l c').2.1 with he
  have h2 : (adv h l c).2.2 - (adv h l c').2.2 = (1 - h) • d + h • e := by
    simp only [adv, hd, he, mul_smul]
    module
  have h3 : ‖e‖ ≤ 3 := by
    have := norm_sub_le ((l c).1⁻¹ • (l c).2.1) ((l c').1⁻¹ • (l c').2.1)
    linarith [rs_vel hl c, rs_vel hl c']
  have h4 : ‖h • e‖ ≤ 3 * h := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    nlinarith
  have h5 : ‖(1 - h) • d‖ = (1 - h) * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  rw [h2]
  constructor
  · have := norm_add_le ((1 - h) • d) (h • e)
    nlinarith [norm_nonneg d]
  · have := norm_sub_le ((1 - h) • d + h • e) (h • e)
    rw [add_sub_cancel_right] at this
    linarith

theorem merged_adv {π : Fin n → Fin n'} (hπ : Function.Surjective π) {l : Fin n → Pt} {l' : Fin n' → Pt} (hl : l ∈ OS n) (h : MergedPts π l l') (r : ℝ) :
    MergedPts π (adv r l) (adv r l') := by
  intro j
  obtain ⟨h1, h2, h3⟩ := h j
  refine ⟨h1, h2, ?_⟩
  have h4 : 0 < (l' j).1 := by
    rw [h1]
    obtain ⟨c, hc⟩ := hπ j
    exact Finset.sum_pos (fun c _ => hl c) ⟨c, by simp [hc]⟩
  have h5 : ∀ (E : ℝ) (_ : 0 < E) (x p : Graf.V2), E • ((1 - r) • x + (r * E⁻¹) • p) = (1 - r) • (E • x) + r • p := fun E hE x p => by
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    congr 2
    · ring
    · field_simp
  simp only [adv]
  rw [h5 _ h4, h3, h2, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => (h5 _ (hl c) _ _).symm

theorem merged_room {π : Fin n → Fin n'} (hπ : Function.Surjective π) {l : Fin n → Pt} {l' : Fin n' → Pt} (hl : l ∈ RS P n) (h : MergedPts π l l') : l' ∈ RS P n' := by
  have hs : ∑ j, (l' j).1 = ∑ c, (l c).1 := by
    simp only [fun j => (h j).1]
    exact Finset.sum_fiberwise (s := Finset.univ) (g := π) (f := fun c => (l c).1)
  refine ⟨fun j => ?_, by rw [hs]; exact hl.2⟩
  obtain ⟨c, hc⟩ := hπ j
  have hne : (Finset.univ.filter fun c => π c = j).Nonempty := ⟨c, by simp [hc]⟩
  obtain ⟨h1, h2, -⟩ := h j
  constructor
  · rw [h1]
    exact (hl.1 c).1.trans_le (Finset.single_le_sum (f := fun c => (l c).1) (fun c _ => (rs_pos hl c).le) (by simp [hc]))
  · rw [h1, h2, Finset.mul_sum]
    exact (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum_of_nonempty hne fun c _ => (hl.1 c).2)

/-- Bounded configurations. -/
def BS (P : CalcParam) (K : ℝ) (n : ℕ) : Set (Fin n → Pt) := RS P n ∩ {l | ∀ c, ‖(l c).2.2‖ < K}

theorem bs_open {K : ℝ} : IsOpen (BS P K n) := by
  have h1 : {l : Fin n → Pt | ∀ c, ‖(l c).2.2‖ < K} = ⋂ c, {l : Fin n → Pt | ‖(l c).2.2‖ < K} := by
    ext l
    simp
  refine rs_open.inter ?_
  rw [h1]
  exact isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)

theorem bs_compact (P : CalcParam) (K : ℝ) (n : ℕ) : ∃ Q : Set (Fin n → Pt), IsCompact Q ∧ BS P K n ⊆ Q ∧ Q ⊆ OS n := by
  refine ⟨Set.pi univ fun _ => Icc (5 / 6 * P.m) (7 / 6 * P.Y) ×ˢ (Metric.closedBall 0 (7 / 6 * (7 / 6 * P.Y)) ×ˢ Metric.closedBall 0 K),
    isCompact_univ_pi fun _ => isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)), fun l hl c _ => ?_, fun l hl c => ?_⟩
  · refine ⟨⟨(rs_low hl.1 c).le, (rs_le hl.1 c).le⟩, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      linarith [rs_mom hl.1 c, rs_le hl.1 c]
    · rw [mem_closedBall_zero_iff]
      exact (hl.2 c).le
  · have h1 := (hl c (mem_univ c)).1.1
    have := P.m_pos
    linarith

/-- A smooth function of configurations with positive energies has bounded derivatives on bounded configurations. -/
theorem cb_bs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin n → Pt) → F} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (OS n)) (K : ℝ) : CB f (BS P K n) := by
  obtain ⟨Q, hQ, h1, h2⟩ := bs_compact P K n
  exact cb_of_compact os_open hQ h2 h1 hf

/-- The interval of the steps. -/
def JJ : Set ℝ := Ioo (-(1 / 4)) (3 / 4)

theorem jj_open : IsOpen JJ := isOpen_Ioo

theorem jj_zero : (0 : ℝ) ∈ JJ := ⟨by norm_num, by norm_num⟩

theorem jj_Icc {a : ℝ} (ha : a ≤ 1 / 2) : Icc 0 a ⊆ JJ := fun b hb => ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- The motion as a function of the step and of a bounded configuration. -/
theorem cb_adv (K : ℝ) : CB (fun z : ℝ × (Fin n → Pt) => adv z.1 z.2) (JJ ×ˢ BS P K n) := by
  obtain ⟨Q, hQ, h1, h2⟩ := bs_compact P K n
  exact cb_of_compact (isOpen_univ.prod os_open) ((isCompact_Icc (a := (-(1 / 4) : ℝ)) (b := 3 / 4)).prod hQ) (prod_mono (subset_univ _) h2) (prod_mono Ioo_subset_Icc_self h1) adv_smooth

/-- A function with bounded derivatives and bounded support, moved by the step `h`. -/
theorem cb_moved {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin n → Pt) → F} (hf : CB f (RS P n)) {K : ℝ} (hK : ∀ l ∈ RS P n, f l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ K) :
    CB (fun z : ℝ × (Fin n → Pt) => f (adv z.1 z.2)) (JJ ×ˢ RS P n) := by
  let K₁ := 4 * (|K| + 3)
  let V : Set (Fin n → Pt) := RS P n ∩ ⋃ c, {l : Fin n → Pt | K₁ - 1 < ‖(l c).2.2‖}
  have hV : IsOpen V := rs_open.inter (isOpen_iUnion fun c => isOpen_lt (by fun_prop) (by fun_prop))
  have h1 : CB (fun z : ℝ × (Fin n → Pt) => f (adv z.1 z.2)) (JJ ×ˢ BS P K₁ n) :=
    hf.comp (cb_adv K₁) (jj_open.prod bs_open) rs_open fun z hz => adv_mem_iff.2 hz.2.1
  have h2 : CB (fun z : ℝ × (Fin n → Pt) => f (adv z.1 z.2)) (JJ ×ˢ V) := by
    refine (cb_const (0 : F) _).congr (jj_open.prod hV) fun z hz => ?_
    obtain ⟨⟨hz1, hz2⟩, hz3, hz4⟩ := hz
    obtain ⟨c, hc⟩ := mem_iUnion.1 hz4
    by_contra hne
    have h3 := hK _ (adv_mem_iff.2 hz3) hne c
    have h4 := adv_norm_ge hz3 c (h := z.1) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h5 : K₁ - 1 < ‖(z.2 c).2.2‖ := hc
    have h6 : 1 / 4 * ‖(z.2 c).2.2‖ ≤ (1 - z.1) * ‖(z.2 c).2.2‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h7 := le_abs_self K
    simp only [K₁] at h5
    linarith
  refine (CB.union (jj_open.prod bs_open) (jj_open.prod hV) h1 h2).mono fun z hz => ?_
  by_cases hb : ∀ c, ‖(z.2 c).2.2‖ < K₁
  · exact Or.inl ⟨hz.1, hz.2, hb⟩
  · push Not at hb
    obtain ⟨c, hc⟩ := hb
    exact Or.inr ⟨hz.1, hz.2, mem_iUnion.2 ⟨c, by change K₁ - 1 < _; linarith⟩⟩

end

end IsingCompleteness.Vel
