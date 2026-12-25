-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Block

/-!
# From symbols to blocks

The cutoffs have compact support, so the function that is quantized for a symbol has the bounds that the calculus for blocks needs, in the variables `(E, p, k)`, `x = z + L k / E`. The constants do not depend on the scale and on the base points.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### The domain of the symbols -/

section room
variable {m Y : ℝ} {n : ℕ}

theorem Room.mono {r r' : ℝ} (hm : 0 < m) (hY : 0 < Y) (hr : r ≤ r') (hr1 : r ≤ 1 / 2) {l : Fin n → Pt} (h : Room m Y r l) : Room m Y r' l := by
  refine ⟨fun c => ?_, h.2.trans_le (by nlinarith)⟩
  obtain ⟨h1, h2⟩ := h.1 c
  have hE : 0 < (l c).1 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

theorem Room.pos {r : ℝ} (hm : 0 < m) (hr1 : r ≤ 1 / 2) {l : Fin n → Pt} (h : Room m Y r l) (c : Fin n) : m / 2 < (l c).1 := by
  have := (h.1 c).1; nlinarith

theorem isOpen_room (r : ℝ) : IsOpen {l : Fin n → Pt | Room m Y r l} := by
  have e : {l : Fin n → Pt | Room m Y r l} = (⋂ c, ({l | (1 - r) * m < (l c).1} ∩ {l | ‖(l c).2.1‖ < (1 + r) * (l c).1})) ∩ {l | ∑ c, (l c).1 < (1 + r) * Y} := by
    ext l; simp [Room]
  rw [e]
  refine (isOpen_iInter_of_finite fun c => ?_).inter (isOpen_lt (by fun_prop) (by fun_prop))
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

/-- Outside of the domain with the room `1/6` the domain with the room `1/7` is far. -/
theorem eventually_not_room (hm : 0 < m) (hY : 0 < Y) {l : Fin n → Pt} (h : ¬ Room m Y (1 / 6) l) : ∀ᶠ l' in nhds l, ¬ Room m Y (1 / 7) l' := by
  set C : Set (Fin n → Pt) := (⋂ c, ({l | (1 - 1 / 7) * m ≤ (l c).1} ∩ {l | ‖(l c).2.1‖ ≤ (1 + 1 / 7) * (l c).1})) ∩ {l | ∑ c, (l c).1 ≤ (1 + 1 / 7) * Y} with hC
  have hcl : IsClosed C := by
    refine (isClosed_iInter fun c => ?_).inter (isClosed_le (by fun_prop) (by fun_prop))
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hl : l ∉ C := fun hc => h <| by
    simp only [hC, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hc
    refine ⟨fun c => ?_, by nlinarith [hc.2]⟩
    obtain ⟨h1, h2⟩ := hc.1 c
    have hE : 0 < (l c).1 := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  filter_upwards [hcl.isOpen_compl.mem_nhds hl] with l' hl' hr
  refine hl' ?_
  simp only [hC, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun c => ⟨(hr.1 c).1.le, (hr.1 c).2.le⟩, hr.2.le⟩

/-- The domain depends on the energies and momenta only. -/
theorem room_congr {r : ℝ} {l l' : Fin n → Pt} (h1 : ∀ c, (l c).1 = (l' c).1) (h2 : ∀ c, (l c).2.1 = (l' c).2.1) (h : Room m Y r l) : Room m Y r l' :=
  ⟨fun c => by rw [← h1, ← h2]; exact h.1 c, by simp only [← h1]; exact h.2⟩

end room

/-! ### The change of the variables -/

section change
variable {n : ℕ}

/-- The variables `(E, p, k / E)`. -/
noncomputable def slow (l : Fin n → Pt) : Fin n → Pt := fun i => ((l i).1, (l i).2.1, (l i).1⁻¹ • (l i).2.2)

/-- A function of configurations in the variables `(E, p, (x - z) / L)`. -/
noncomputable def lift (L : ℝ) (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ) (u : Fin n → Pt) : ℂ :=
  F fun i => ((u i).1, (u i).2.1, !₂[(z i).1, (z i).2] + L • (u i).2.2)

/-- The configuration of the values `l` of the generators. -/
noncomputable def cfg (L : ℝ) (z : Fin n → Plane) (l : Fin n → Pt) : Fin n → Pt := fun i => ptAt (z i) L (l i)

theorem lift_slow (L : ℝ) (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : lift L z F (slow l) = F (cfg L z l) := by
  unfold lift slow cfg ptAt
  simp only [smul_smul, div_eq_mul_inv]

theorem symDeriv_cfg (L : ℝ) (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) (N : ℕ) :
    symDeriv L N F (cfg L z l) = ‖iteratedFDeriv ℝ N (lift L z F) (slow l)‖ := by
  have e : (fun u => F (movePts L (cfg L z l) u)) = fun u => lift L z F (slow l + u) := by
    funext u
    unfold lift slow cfg ptAt movePts
    congr 1
    funext i
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add, smul_smul, div_eq_mul_inv, add_assoc]
  unfold symDeriv
  rw [e, iteratedFDeriv_comp_add_left, add_zero]

theorem slow_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) (slow (n := n)) {l | ∀ i, 0 < (l i).1} := by
  refine contDiffOn_pi.2 fun i => ?_
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun l : Fin n → Pt => (l i).1) {l | ∀ i, 0 < (l i).1} := by fun_prop
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun l : Fin n → Pt => (l i).2.1) {l | ∀ i, 0 < (l i).1} := by fun_prop
  have h3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun l : Fin n → Pt => (l i).2.2) {l | ∀ i, 0 < (l i).1} := by fun_prop
  exact h1.prodMk (h2.prodMk ((h1.inv fun l hl => (hl i).ne').smul h3))

theorem lift_contDiffOn {P : CalcParam} (L : ℝ) (z : Fin n → Plane) {F : (Fin n → Pt) → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F {l | Room P.m P.Y (1 / 6) l}) :
    ContDiffOn ℝ (⊤ : ℕ∞) (lift L z F) {l | Room P.m P.Y (1 / 6) l} := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun u : Fin n → Pt => (fun i => ((u i).1, (u i).2.1, !₂[(z i).1, (z i).2] + L • (u i).2.2) : Fin n → Pt) := by
    refine contDiff_pi.2 fun i => ?_
    fun_prop
  exact hF.comp h.contDiffOn fun l hl => room_congr (fun _ => rfl) (fun _ => rfl) hl

end change

/-! ### Bounds for the derivatives -/

section bounds
variable {P : CalcParam} (𝒟 : OpData P) (n : ℕ)

theorem Y_pos (P : CalcParam) : 0 < P.Y := P.m_pos.trans_le P.Y_large

/-- The product of the cutoffs. -/
noncomputable def cutf (l : Fin n → Pt) : ℝ := 𝒟.χ n l * ∏ i, 𝒟.ρ (l i)

theorem cutf_contDiff : ContDiff ℝ (⊤ : ℕ∞) (cutf 𝒟 n) := by
  refine (𝒟.χ_smooth n).mul (contDiff_prod fun i _ => ?_)
  exact 𝒟.ρ_smooth.comp (by fun_prop)

theorem cutf_ne {l : Fin n → Pt} (h : cutf 𝒟 n l ≠ 0) : Room P.m P.Y (1 / 7) l ∧ ∀ i, 𝒟.ρ (l i) ≠ 0 := by
  refine ⟨?_, fun i hi => h ?_⟩
  · by_contra hr; exact h (by rw [cutf, 𝒟.χ_zero n l hr, zero_mul])
  · rw [cutf, Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]

theorem cutf_compact : HasCompactSupport (cutf 𝒟 n) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin n → Pt) (8 * P.Y + 𝒟.κ)) fun l hl => ?_
  have h := (cutf_ne 𝒟 n (Function.mem_support.1 hl)).2
  have hY := Y_pos P
  have hκ := 𝒟.κ_pos
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := 𝒟.ρ_zero _ (h i)
  have hm := P.m_pos
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨by linarith, by linarith⟩⟩
  rw [Real.norm_of_nonneg (by linarith)]; linarith

theorem cutf_range (l : Fin n → Pt) : 0 ≤ cutf 𝒟 n l ∧ cutf 𝒟 n l ≤ 1 := by
  have h1 := 𝒟.χ_range n l
  have h2 : 0 ≤ ∏ i, 𝒟.ρ (l i) := Finset.prod_nonneg fun i _ => (𝒟.ρ_range _).1
  have h3 : ∏ i, 𝒟.ρ (l i) ≤ 1 := Finset.prod_le_one₀ (fun i _ => (𝒟.ρ_range _).1) fun i _ => (𝒟.ρ_range _).2
  exact ⟨mul_nonneg h1.1 h2, mul_le_one₀ h1.2 h2 h3⟩

theorem blk_eq (L : ℝ) (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : 𝒟.blk L z F l = (cutf 𝒟 n l : ℂ) * F (cfg L z l) := rfl

theorem blk_eq_lift (L : ℝ) (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ) : 𝒟.blk L z F = fun l => (cutf 𝒟 n l : ℂ) * (lift L z F ∘ slow) l := by
  funext l; rw [blk_eq, Function.comp_apply, lift_slow]

theorem blk_ne {L : ℝ} {z : Fin n → Plane} {F : (Fin n → Pt) → ℂ} {l : Fin n → Pt} (h : 𝒟.blk L z F l ≠ 0) : cutf 𝒟 n l ≠ 0 ∧ F (cfg L z l) ≠ 0 := by
  rw [blk_eq] at h
  exact ⟨fun h0 => h (by rw [h0]; simp), fun h0 => h (by rw [h0, mul_zero])⟩

theorem room_of_cutf {l : Fin n → Pt} (h : cutf 𝒟 n l ≠ 0) : Room P.m P.Y (1 / 6) l :=
  Room.mono P.m_pos (Y_pos P) (by norm_num) (by norm_num) (cutf_ne 𝒟 n h).1

theorem room_cfg {r L : ℝ} {z : Fin n → Plane} {l : Fin n → Pt} : Room P.m P.Y r (cfg L z l) ↔ Room P.m P.Y r l :=
  ⟨room_congr (fun _ => rfl) fun _ => rfl, room_congr (fun _ => rfl) fun _ => rfl⟩

theorem blk_eventually_zero (L : ℝ) (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ) {l : Fin n → Pt} (h : ¬ Room P.m P.Y (1 / 6) l) : 𝒟.blk L z F =ᶠ[nhds l] fun _ => 0 := by
  filter_upwards [eventually_not_room P.m_pos (Y_pos P) h] with l' hl'
  rw [blk_eq]
  have : cutf 𝒟 n l' = 0 := by
    by_contra h0; exact hl' (cutf_ne 𝒟 n h0).1
  rw [this]; simp

theorem blk_contDiff (L : ℝ) (z : Fin n → Plane) {F : (Fin n → Pt) → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F {l | Room P.m P.Y (1 / 6) l}) :
    ContDiff ℝ (⊤ : ℕ∞) (𝒟.blk L z F) := by
  refine contDiff_iff_contDiffAt.2 fun l => ?_
  by_cases h : Room P.m P.Y (1 / 6) l
  · rw [blk_eq_lift]
    have ho := isOpen_room (n := n) (m := P.m) (Y := P.Y) (1 / 6)
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (lift L z F ∘ slow) {l | Room P.m P.Y (1 / 6) l} :=
      (lift_contDiffOn L z hF).comp (slow_contDiffOn.mono fun l hl i => (half_pos P.m_pos).trans (Room.pos P.m_pos (by norm_num) hl i))
        fun l hl => room_congr (fun _ => rfl) (fun _ => rfl) hl
    exact (Complex.ofRealCLM.contDiff.comp (cutf_contDiff 𝒟 n)).contDiffAt.mul (h1.contDiffAt (ho.mem_nhds h))
  · exact contDiffAt_const.congr_of_eventuallyEq (blk_eventually_zero 𝒟 n L z F h)

/-- The derivatives of the quantized function are bounded by the derivatives of the symbol. -/
theorem blk_deriv_le (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ), ContDiffOn ℝ (⊤ : ℕ∞) F {l | Room P.m P.Y (1 / 6) l} → ∀ l,
    (¬ Room P.m P.Y (1 / 6) l → ‖iteratedFDeriv ℝ N (𝒟.blk L z F) l‖ = 0) ∧
      ‖iteratedFDeriv ℝ N (𝒟.blk L z F) l‖ ≤ C * ∑ i ∈ Finset.range (N + 1), symDeriv L i F (cfg L z l) := by
  set g : (Fin n → Pt) → ℂ := fun l => (cutf 𝒟 n l : ℂ) with hg
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp (cutf_contDiff 𝒟 n)
  have hgc : HasCompactSupport g := (cutf_compact 𝒟 n).comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  set V : Set (Fin n → Pt) := {l | ∀ i, 0 < (l i).1} with hV
  have hVo : IsOpen V := by
    have : V = ⋂ i, {l | 0 < (l i).1} := by ext l; simp [hV]
    rw [this]; exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop)
  have hKV : tsupport g ⊆ V := by
    have hcl : IsClosed (⋂ i, {l : Fin n → Pt | P.m / 8 ≤ (l i).1}) := isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
    refine (closure_minimal (fun l hl => ?_) hcl).trans fun l hl i => ?_
    · have h0 : cutf 𝒟 n l ≠ 0 := fun h0 => hl (by simp [hg, h0])
      exact Set.mem_iInter.2 fun i => (𝒟.ρ_zero _ ((cutf_ne 𝒟 n h0).2 i)).1
    · have h1 : P.m / 8 ≤ (l i).1 := Set.mem_iInter.1 hl i
      have := P.m_pos
      exact lt_of_lt_of_le (by linarith) h1
  have hG : ∀ i : ℕ, ∃ G : ℝ, 0 ≤ G ∧ ∀ l, ‖iteratedFDeriv ℝ i g l‖ ≤ G := fun i => by
    obtain ⟨G, hG⟩ := (hgc.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous (hgs.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    exact ⟨G, (norm_nonneg _).trans (hG 0), hG⟩
  have hD : ∀ i : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ l ∈ tsupport g, ‖iteratedFDeriv ℝ i (slow (n := n)) l‖ ≤ D := fun i => by
    have h1 : ContinuousOn (iteratedFDeriv ℝ i (slow (n := n))) V :=
      (slow_contDiffOn.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top) hVo.uniqueDiffOn).congr fun l hl =>
        (iteratedFDerivWithin_of_isOpen i hVo hl).symm
    obtain ⟨D, hD⟩ := hgc.isCompact.exists_bound_of_continuousOn (h1.mono hKV)
    exact ⟨max D 0, le_max_right _ _, fun l hl => (hD l hl).trans (le_max_left _ _)⟩
  choose G hG0 hG using hG
  choose D hD0 hD using hD
  set D₁ : ℝ := 1 + ∑ i ∈ Finset.range (N + 1), D i with hD₁
  have hD₁1 : 1 ≤ D₁ := by rw [hD₁]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (N + 1)) => hD0 i]
  have hDi : ∀ i ≤ N, D i ≤ D₁ := fun i hi => by
    have := Finset.single_le_sum (fun i _ => hD0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hi) : i ∈ Finset.range (N + 1))
    rw [hD₁]; linarith
  refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * G i * ((N - i).factorial * D₁ ^ (N - i)), Finset.sum_nonneg fun i _ => by have := hG0 i; positivity, fun L z F hF l => ?_⟩
  have hsn : 0 ≤ ∑ i ∈ Finset.range (N + 1), symDeriv L i F (cfg L z l) := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hzero : (𝒟.blk L z F =ᶠ[nhds l] fun _ => 0) → ‖iteratedFDeriv ℝ N (𝒟.blk L z F) l‖ = 0 := fun h => by
    rw [(h.iteratedFDeriv ℝ N).eq_of_nhds]
    simp
  refine ⟨fun h => hzero (blk_eventually_zero 𝒟 n L z F h), ?_⟩
  have hC0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * G i * ((N - i).factorial * D₁ ^ (N - i)) :=
    Finset.sum_nonneg fun i _ => by have := hG0 i; positivity
  by_cases hr : Room P.m P.Y (1 / 6) l
  swap
  · rw [hzero (blk_eventually_zero 𝒟 n L z F hr)]; positivity
  by_cases hl : l ∈ tsupport g
  swap
  · have : 𝒟.blk L z F =ᶠ[nhds l] fun _ => 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hl)] with l' hl'
      rw [blk_eq]
      have h0 : (cutf 𝒟 n l' : ℂ) = 0 := hl'
      rw [h0, zero_mul]
    rw [hzero this]; positivity
  -- the main case
  set W : Set (Fin n → Pt) := {l | Room P.m P.Y (1 / 6) l} with hW
  have hWo : IsOpen W := isOpen_room (1 / 6)
  have hWV : W ⊆ V := fun l hl i => (half_pos P.m_pos).trans (Room.pos P.m_pos (by norm_num) hl i)
  have hmap : Set.MapsTo (slow (n := n)) W W := fun l hl => room_congr (fun _ => rfl) (fun _ => rfl) hl
  have hlift := lift_contDiffOn L z hF
  have hh : ContDiffOn ℝ (⊤ : ℕ∞) (lift L z F ∘ slow) W := hlift.comp (slow_contDiffOn.mono hWV) hmap
  have hcomp : ∀ j ≤ N, ‖iteratedFDerivWithin ℝ j (lift L z F ∘ slow) W l‖ ≤ j.factorial * (∑ i ∈ Finset.range (N + 1), symDeriv L i F (cfg L z l)) * D₁ ^ j := fun j hj => by
    refine norm_iteratedFDerivWithin_comp_le hlift (slow_contDiffOn.mono hWV) (by exact_mod_cast le_top) hWo.uniqueDiffOn hWo.uniqueDiffOn hmap hr (fun i hi => ?_) fun i hi1 hi => ?_
    · rw [iteratedFDerivWithin_of_isOpen i hWo (hmap hr), ← symDeriv_cfg]
      exact Finset.single_le_sum (f := fun i => symDeriv L i F (cfg L z l)) (fun i _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
    · rw [iteratedFDerivWithin_of_isOpen i hWo hr]
      refine (hD i l hl).trans ((hDi i (hi.trans hj)).trans ?_)
      calc D₁ = D₁ ^ 1 := (pow_one _).symm
        _ ≤ D₁ ^ i := pow_le_pow_right₀ hD₁1 hi1
  have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := N) hgs.contDiffOn hh hWo.uniqueDiffOn hr (by exact_mod_cast le_top)
  rw [blk_eq_lift, ← iteratedFDerivWithin_of_isOpen N hWo hr, Finset.sum_mul]
  refine hmul.trans (Finset.sum_le_sum fun i hi => ?_)
  have h1 : ‖iteratedFDerivWithin ℝ i g W l‖ ≤ G i := by rw [iteratedFDerivWithin_of_isOpen i hWo hr]; exact hG i l
  calc (N.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i g W l‖ * ‖iteratedFDerivWithin ℝ (N - i) (lift L z F ∘ slow) W l‖
      ≤ (N.choose i : ℝ) * G i * ((N - i).factorial * (∑ i ∈ Finset.range (N + 1), symDeriv L i F (cfg L z l)) * D₁ ^ (N - i)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (hcomp _ (Nat.sub_le _ _)) (norm_nonneg _) (by have := hG0 i; positivity)
    _ = _ := by ring

end bounds

end Steps
end IsingCompleteness
