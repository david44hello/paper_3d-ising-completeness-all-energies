-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoCommon

/-!
# Two cuttings: comparison of the refined operators

`ends_sub_low` bounds the difference of two energy cutoffs `𝒟.ends` and `𝒟'.ends` on occupied vectors whose energies exceed `41/40 min(Y, Y')` by at most `δ`: since both cutoffs equal one up to `41/40 min(Y, Y')`, their difference vanishes there to every order. `syn_ends_eq` and `fineOp_eq` deduce that the refined operators on the common pieces agree for both sets of data.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB Blk

/-! ### Common parameters and finite sums -/

section aux

/-- Common parameters with the smaller energy bound and faster derivative growth. -/
noncomputable def minParam (P P' : CalcParam) (hmm : P.m = P'.m) : CalcParam where
  m := P.m
  Y := min P.Y P'.Y
  δ := max P.δ P'.δ
  ε₀ := min P.ε₀ P'.ε₀
  ε₂ := min P.ε₂ P'.ε₂
  m_pos := P.m_pos
  Y_large := le_min P.Y_large (hmm.trans_le P'.Y_large)
  δ_pos := lt_of_lt_of_le P.δ_pos (le_max_left _ _)
  δ_small := by
    have hm := P.m_pos
    have hm' := P'.m_pos
    have hY0 : 0 < min P.Y P'.Y := lt_min (Y_pos P) (Y_pos P')
    rcases max_cases P.δ P'.δ with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
      refine le_trans ?_ P.δ_small
      have h2 : (1 + min P.Y P'.Y / P.m) ^ 4 ≤ (1 + P.Y / P.m) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (add_le_add_right (div_le_div_of_nonneg_right (min_le_left _ _) hm.le) 1) 4
      nlinarith [P.δ_pos]
    · rw [h1, hmm]
      refine le_trans ?_ P'.δ_small
      have h2 : (1 + min P.Y P'.Y / P'.m) ^ 4 ≤ (1 + P'.Y / P'.m) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (add_le_add_right (div_le_div_of_nonneg_right (min_le_right _ _) hm'.le) 1) 4
      nlinarith [P'.δ_pos]
  ε₀_pos := lt_min P.ε₀_pos P'.ε₀_pos
  ε₀_small := le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans P.ε₀_small)
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans P'.ε₀_small)

theorem minParam_n₀ (P P' : CalcParam) (hmm : P.m = P'.m) : (minParam P P' hmm).n₀ = min P.n₀ P'.n₀ := by
  unfold CalcParam.n₀ minParam
  simp only [hmm]
  rcases le_total P.Y P'.Y with h | h
  · rw [min_eq_left h]
    exact (min_eq_left (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) P'.m_pos.le))).symm
  · rw [min_eq_right h]
    exact (min_eq_right (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) P'.m_pos.le))).symm

theorem sum_fin_range {X : Type} [AddCommMonoid X] (m : ℕ) (f : ℕ → X) :
    ∑ i : Fin m, f i = ∑ i ∈ Finset.range m, f i :=
  Finset.sum_bij (fun (i : Fin m) _ => (i : ℕ)) (fun i _ => Finset.mem_range.2 i.2)
    (fun i _ j _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.1 hk⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ => rfl

/-- Cauchy-Schwarz for finite sums of real numbers. -/
theorem sq_sum_le_card_sq {α : Type} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have he : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i, ∑ j ∈ s, (f i - f j) ^ 2 = (s.card : ℝ) * f i ^ 2 - 2 * (f i * ∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i => by
      have k1 : ∀ j, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := fun j => by ring
      simp only [k1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

end aux

/-! ### Difference of two energy cutoffs -/

section endsDiff

/-- A smooth function that vanishes on `[a, E₀]` (`a < E₀`) is bounded by `B (x - E₀)^M` on `[E₀, E₀ + 1]`. -/
theorem flat_pow_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {a E₀ : ℝ} (ha : a < E₀)
    (h0 : ∀ x, a ≤ x → x ≤ E₀ → ψ x = 0) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, E₀ ≤ x → x ≤ E₀ + 1 → |ψ x| ≤ B * (x - E₀) ^ M := by
  have hopen : ∀ (k : ℕ) (x : ℝ), x ∈ Set.Ioo a E₀ → iteratedDeriv k ψ x = 0 := fun k => by
    induction k with
    | zero => intro x hx; exact h0 x hx.1.le hx.2.le
    | succ k ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k ψ =ᶠ[nhds x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => ih y hy
      rw [hev.deriv_eq, deriv_const]
  have hat : ∀ k : ℕ, iteratedDeriv k ψ E₀ = 0 := fun k => by
    let seq : ℕ → ℝ := fun m => E₀ - (E₀ - a) / ((m : ℝ) + 2)
    have hmem : ∀ m : ℕ, seq m ∈ Set.Ioo a E₀ := fun m => by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have hd1 : 0 < (E₀ - a) / ((m : ℝ) + 2) := div_pos (by linarith) (by linarith)
      have hd2 : (E₀ - a) / ((m : ℝ) + 2) ≤ (E₀ - a) / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hm2
      exact ⟨by simp only [seq]; linarith, by simp only [seq]; linarith⟩
    have htend : Tendsto seq atTop (nhds E₀) := by
      have h1 : Tendsto (fun m : ℕ => (E₀ - a) / ((m : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa [seq] using tendsto_const_nhds.sub h1
    have hc := ((hψ.continuous_iteratedDeriv k (by exact_mod_cast le_top)).tendsto E₀).comp htend
    have hzero : (iteratedDeriv k ψ ∘ seq) = fun _ => 0 := funext fun m => hopen k (seq m) (hmem m)
    rw [hzero] at hc
    exact tendsto_nhds_unique hc tendsto_const_nhds
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hψ.continuous_iteratedDeriv M (by exact_mod_cast le_top)).continuousOn (s := Set.Icc E₀ (E₀ + 1)))
  set B := max B₀ 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  have hind : ∀ j ≤ M, ∀ x ∈ Set.Icc E₀ (E₀ + 1), ‖iteratedDeriv (M - j) ψ x‖ ≤ B * (x - E₀) ^ j := by
    intro j
    induction j with
    | zero =>
      intro _ x hx
      rw [Nat.sub_zero, pow_zero, mul_one]
      exact (hB₀ x hx).trans (le_max_left _ _)
    | succ j ih =>
      intro hj x hx
      set f := iteratedDeriv (M - (j + 1)) ψ with hf
      have hdf : Differentiable ℝ f := hψ.differentiable_iteratedDeriv _ (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top _))
      have hsub : M - (j + 1) + 1 = M - j := by omega
      have hder : deriv f = iteratedDeriv (M - j) ψ := by rw [hf, ← iteratedDeriv_succ, hsub]
      have hbd : ∀ t ∈ Set.Icc E₀ x, ‖deriv f t‖ ≤ B * (x - E₀) ^ j := fun t ht => by
        rw [hder]
        refine (ih (Nat.le_of_succ_le hj) t ⟨ht.1, ht.2.trans hx.2⟩).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.2 ht.1) (by linarith [ht.2]) j) hB0
      have hmvt := (convex_Icc E₀ x).norm_image_sub_le_of_norm_deriv_le (fun t _ => hdf t) hbd
        (Set.left_mem_Icc.2 hx.1) (Set.right_mem_Icc.2 hx.1)
      rw [hf, hat, sub_zero, Real.norm_of_nonneg (sub_nonneg.2 hx.1)] at hmvt
      calc ‖iteratedDeriv (M - (j + 1)) ψ x‖ ≤ B * (x - E₀) ^ j * (x - E₀) := hmvt
        _ = B * (x - E₀) ^ (j + 1) := by rw [pow_succ, mul_assoc]
  refine ⟨B, hB0, fun x hx1 hx2 => ?_⟩
  have h1 := hind M le_rfl x ⟨hx1, hx2⟩
  rwa [Nat.sub_self, iteratedDeriv_zero, Real.norm_eq_abs] at h1

/-- Two energy cutoffs agree up to `O(δ^M)` on occupied vectors with energies at most `41/40 min(Y, Y') + δ`. -/
theorem ends_sub_low {S : ScalingSequence} {T : ScalingLimit S} {P P' : CalcParam}
    (𝒟 : OpData P) (𝒟' : OpData P') (hm : P.m = T.m) (hm' : P'.m = T.m) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ι : Type) [Fintype ι] (δ : ℝ) (u : T.HH ι),
      0 ≤ δ → δ ≤ 1 → T.Occupied u →
      EnergiesIn (T.stepH ι) (Set.Iic (41 / 40 * min P.Y P'.Y + δ)) u →
      ‖𝒟.ends T ι u - 𝒟'.ends T ι u‖ ≤ B * δ ^ M * ‖u‖ := by
  have hm0 := T.m_pos
  have hmY : T.m ≤ min P.Y P'.Y := le_min (hm ▸ P.Y_large) (hm' ▸ P'.Y_large)
  set E₀ := 41 / 40 * min P.Y P'.Y with hE₀
  have hmE₀ : T.m / 2 < E₀ := by rw [hE₀]; linarith
  set ψ : ℝ → ℝ := fun x => 𝒟.φ x - 𝒟'.φ x with hψdef
  have hψs : ContDiff ℝ (⊤ : ℕ∞) ψ := 𝒟.φ_smooth.sub 𝒟'.φ_smooth
  have hψ0 : ∀ x, T.m / 2 ≤ x → x ≤ E₀ → ψ x = 0 := fun x hx1 hx2 => by
    have c1 : 𝒟.φ x = 1 := 𝒟.φ_one x (by rw [hm]; exact hx1) (hx2.trans (by rw [hE₀]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))
    have c2 : 𝒟'.φ x = 1 := 𝒟'.φ_one x (by rw [hm']; exact hx1) (hx2.trans (by rw [hE₀]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)))
    simp [ψ, c1, c2]
  obtain ⟨B, hB0, hB⟩ := flat_pow_bound hψs hmE₀ hψ0 M
  refine ⟨B, hB0, fun ι _ δ u hδ0 hδ1 ho hu => ?_⟩
  unfold OpData.ends ScalingLimit.ecut
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, show T.occ u = u from ho]
  split_ifs with hι
  · rw [sub_self, norm_zero]; positivity
  · have : Nonempty ι := not_isEmpty_iff.1 hι
    obtain ⟨Λ₁, hΛ₁⟩ := 𝒟.φ_gevrey
    obtain ⟨Λ₂, hΛ₂⟩ := 𝒟'.φ_gevrey
    have hc₁ : Continuous (ofEnergy 𝒟.φ) := Clus.continuous_ofEnergy (by linarith [P.m_pos]) hΛ₁
    have hc₂ : Continuous (ofEnergy 𝒟'.φ) := Clus.continuous_ofEnergy (by linarith [P'.m_pos]) hΛ₂
    set g : ℝ → ℝ := fun x => ofEnergy 𝒟.φ x - ofEnergy 𝒟'.φ x with hg
    have hgc : Continuous g := hc₁.sub hc₂
    have esub : funOf 𝒟.φ (T.stepH ι) u - funOf 𝒟'.φ (T.stepH ι) u = cfc g (T.stepH ι) u := by
      unfold funOf
      rw [← sub_apply, ← cfc_sub (ofEnergy 𝒟.φ) (ofEnergy 𝒟'.φ) (T.stepH ι) hc₁.continuousOn hc₂.continuousOn]
    rw [esub]
    set x₀ := Real.exp (-(T.m / 2)) with hx₀
    set x₁ := Real.exp (-(E₀ + δ)) with hx₁
    have hx₁0 : 0 < x₁ := Real.exp_pos _
    have hx₁₀ : x₁ ≤ x₀ := Real.exp_le_exp.2 (by linarith)
    set g₁ : ℝ → ℝ := fun x => g (max x₁ (min x x₀)) with hg₁
    set g₂ : ℝ → ℝ := fun x => g (min x x₀) - g (max x₁ (min x x₀)) with hg₂
    set g₃ : ℝ → ℝ := fun x => g (max x x₀) - g x₀ with hg₃
    have hc_g₁ : Continuous g₁ := hgc.comp (continuous_const.max (continuous_id.min continuous_const))
    have hc_g₂ : Continuous g₂ := (hgc.comp (continuous_id.min continuous_const)).sub hc_g₁
    have hc_g₃ : Continuous g₃ := (hgc.comp (continuous_id.max continuous_const)).sub continuous_const
    have eg : g = fun x => (g₁ x + g₂ x) + g₃ x := by
      funext x
      rcases le_total x x₀ with hx | hx
      · simp [hg₁, hg₂, hg₃, min_eq_left hx, max_eq_right hx]
      · simp [hg₁, hg₂, hg₃, min_eq_right hx, max_eq_right hx₁₀, max_eq_left hx]
    have z₂ : cfc g₂ (T.stepH ι) u = 0 := hu g₂ hc_g₂ fun E hE => by
      have hE' : E ≤ E₀ + δ := hE
      have k1 : x₁ ≤ min (Real.exp (-E)) x₀ := le_min (Real.exp_le_exp.2 (neg_le_neg hE')) hx₁₀
      simp only [hg₂, max_eq_right k1, sub_self]
    have z₃ : cfc g₃ (T.stepH ι) u = 0 := by
      rw [show u = T.occ u from ho.symm]
      have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
      have hcm : T.m / 2 < Fintype.card ι * T.m := by nlinarith
      refine cfc_occ_eq_zero T ι (x₀ := x₀) (Real.exp_lt_exp.2 (neg_lt_neg hcm)) hc_g₃ (fun x hx => ?_) u
      simp only [hg₃, max_eq_right hx, sub_self]
    have ecfc : cfc g (T.stepH ι) u = cfc g₁ (T.stepH ι) u := by
      rw [eg, cfc_add (f := fun x => g₁ x + g₂ x) (g := g₃) (a := T.stepH ι) (hc_g₁.add hc_g₂).continuousOn hc_g₃.continuousOn,
        cfc_add (f := g₁) (g := g₂) (a := T.stepH ι) hc_g₁.continuousOn hc_g₂.continuousOn]
      simp [z₂, z₃]
    rw [ecfc]
    have hnorm : ‖cfc g₁ (T.stepH ι)‖ ≤ B * δ ^ M := by
      refine norm_cfc_le (by positivity) fun x _ => ?_
      set y := max x₁ (min x x₀) with hy
      have hy1 : x₁ ≤ y := le_max_left _ _
      have hy2 : y ≤ x₀ := max_le hx₁₀ (min_le_right _ _)
      have hy0 : 0 < y := hx₁0.trans_le hy1
      have hl1 : T.m / 2 ≤ -Real.log y := by
        have := Real.log_le_log hy0 hy2
        rw [hx₀, Real.log_exp] at this
        linarith
      have hl2 : -Real.log y ≤ E₀ + δ := by
        have := Real.log_le_log hx₁0 hy1
        rw [hx₁, Real.log_exp] at this
        linarith
      change ‖ofEnergy 𝒟.φ y - ofEnergy 𝒟'.φ y‖ ≤ _
      unfold ofEnergy
      rw [ite_eq_right (not_le.2 hy0), ite_eq_right (not_le.2 hy0), Real.norm_eq_abs]
      change |ψ (-Real.log y)| ≤ _
      rcases le_or_gt (-Real.log y) E₀ with hle | hgt
      · rw [hψ0 _ hl1 hle, abs_zero]; positivity
      · refine (hB _ hgt.le (by linarith)).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) M) hB0
    exact (cfc g₁ (T.stepH ι)).le_of_opNorm_le hnorm u

end endsDiff

/-! ### Synthesis with different energy cutoffs -/

section synDiff
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

theorem energiesIn_smul {ι : Type} [Fintype ι] {Y : ℝ} (c : ℂ) {u : T.HH ι}
    (hu : EnergiesIn (T.stepH ι) (Set.Iic Y) u) :
    EnergiesIn (T.stepH ι) (Set.Iic Y) (c • u) := fun g hg h0 => by
  rw [map_smul, hu g hg h0, smul_zero]

theorem energiesIn_finsetSum {α ι : Type} [Fintype ι] {Y : ℝ} (s : Finset α) (f : α → T.HH ι)
    (hf : ∀ a ∈ s, EnergiesIn (T.stepH ι) (Set.Iic Y) (f a)) :
    EnergiesIn (T.stepH ι) (Set.Iic Y) (∑ a ∈ s, f a) := fun g hg h0 => by
  rw [map_sum]
  exact Finset.sum_eq_zero fun a ha => hf a ha g hg h0

theorem blkOp_zero {W W' : Type} {n : ℕ} {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ}
    {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {G : W → W' → (Fin n → Pt) → ℂ}
    (hG : IsBlk P K L A z z' G) (v : T.Fam (Idx.pts W n)) :
    blkOp T z L (fun (_ : W) (_ : W') (_ : Fin n → Pt) => (0 : ℂ)) v = 0 := by
  have heq : (fun (_ : W) (_ : W') (_ : Fin n → Pt) => (0 : ℂ)) = fun w w' l => G w w' l - G w w' l := by
    funext w w' l; exact (sub_self _).symm
  rw [heq, ← blkOp_sub T hG hG v (isBlk_sub hG hG), sub_self]

/-- For `n = 0`, synthesis of `blkOp` on an `IsSym` symbol agrees for any two energy cutoffs. -/
theorem syn_ends_zero {P P' : CalcParam} (hm : P.m = T.m) (hm' : P'.m = T.m)
    (𝒟 : OpData P) (𝒟' : OpData P') {K : ℕ → ℝ} {L A : ℝ} (hL1 : 1 ≤ L)
    {𝒯₁ : Cutting} {I J : Idx} {𝒩₁ : Lists 𝒯₁ I} {ℳ₂ : Lists 𝒯₁ J} {Ψ : Sym I J}
    (hΨ : IsSym P K L A Ψ) (hn : 0 ≤ P.n₀) (hn' : 0 ≤ P'.n₀)
    (hb₂ : FrameB Em P.n₀ ℳ₂) (hb₂' : FrameB Em P'.n₀ ℳ₂)
    (w : T.Fam (Idx.pts (NIx 𝒯₁ 𝒩₁ 0) 0)) :
    syn Em 𝒟 hm hb₂ hn (blkOp T (fun x : NIx 𝒯₁ 𝒩₁ 0 => nbase x) L (blkF 𝒟 L Ψ) w) =
      syn Em 𝒟' hm' hb₂' hn' (blkOp T (fun x : NIx 𝒯₁ 𝒩₁ 0 => nbase x) L (blkF 𝒟 L Ψ) w) := by
  set y := blkOp T (fun x : NIx 𝒯₁ 𝒩₁ 0 => nbase x) L (blkF 𝒟 L Ψ) w
  refine lp.ext (funext fun z => ?_)
  rw [syn_apply, syn_apply]
  by_cases hι : IsEmpty (J.ι z)
  · have e1 : 𝒟.ends T (J.ι z) = T.occ := by
      unfold OpData.ends ScalingLimit.ecut; rw [ite_eq_left hι, ContinuousLinearMap.id_comp]
    have e2 : 𝒟'.ends T (J.ι z) = T.occ := by
      unfold OpData.ends ScalingLimit.ecut; rw [ite_eq_left hι, ContinuousLinearMap.id_comp]
    rw [e1, e2]
  · obtain ⟨j₀⟩ := not_isEmpty_iff.1 hι
    obtain ⟨Ka, hKa⟩ := exists_isBlk 𝒟 K P.n₀
    obtain ⟨Cn, hnorm⟩ := blk_apply (T := T) (P := P) Ka P.n₀
    have hsum0 : ∀ q' : Names 𝒯₁ (ℳ₂ z) 0, y ⟨z, q'⟩ = 0 := fun q' => by
      have hB0 := hKa L A 𝒯₁ I J 𝒩₁ ℳ₂ Ψ 0 hL1 (Nat.zero_le _) hΨ
      have hspec := (hnorm L hL1 _ _ 0 _ _ _ A (Nat.zero_le _) hB0).2 w ⟨z, q'⟩
      rw [hspec.2.1]
      have hterm0 : ∀ x : NIx 𝒯₁ 𝒩₁ 0, blkF 𝒟 L Ψ x ⟨z, q'⟩ = fun _ => 0 := fun x => by
        by_cases hi : ids x.2 = ids q'
        · rw [blkF_eq_blk 𝒟 hi]
          funext l
          by_cases hψ0 : Ψ x.1 z 0 x.2.fac q'.fac (cfg L (nbase x) l) = 0
          · rw [blk_eq, hψ0, mul_zero]
          · exfalso
            obtain ⟨i, -⟩ := (hΨ.occupied _ _ _ _ _ _ hψ0).2 j₀
            exact Fin.elim0 i
        · exact blkF_eq_zero 𝒟 hi
      refine Eq.trans (congrArg tsum (funext fun x => ?_)) tsum_zero
      simp only [hterm0 x, quant_zero]
      exact ContinuousLinearMap.zero_apply _
    have hzero : (∑ q : Names 𝒯₁ (ℳ₂ z) 0, Em.readH q.fac q.cell (T.occ (ι := Fin 0) (y ⟨z, q⟩))) = 0 :=
      Finset.sum_eq_zero fun q' _ =>
        (congrArg (Em.readH q'.fac q'.cell) ((congrArg (T.occ (ι := Fin 0)) (hsum0 q')).trans (map_zero (T.occ (ι := Fin 0))))).trans (map_zero _)
    rw [hzero, map_zero, map_zero]

/-- Norm, occupancy, energy, and Schur tail bound for `intOp` over small motions. -/
theorem intOp_small_tails {P : CalcParam} (𝒟 : OpData P) {R : ℝ} {Ka : ℕ → ℝ} {L A Bm q c c₂ b₂ e₃ : ℝ}
    {𝒯₁ : Cutting} {I J : Idx} {𝒩₁ : Lists 𝒯₁ I} {ℳ₂ : Lists 𝒯₁ J} {Ψ : Sym I J} {n : ℕ}
    (hM : IsMat R Ka (L ^ P.δ) A (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) (fun y : NIx 𝒯₁ ℳ₂ n => nbase y) (blkF 𝒟 L Ψ))
    (hBm0 : 0 ≤ Bm) (hBm_le : massC R Ka n * A * (L ^ P.δ) ^ (5 * n) ≤ Bm)
    (hq : 0 ≤ q) (he₃0 : 0 ≤ e₃)
    (he25_le : Real.exp (L ^ (1 / 25 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ e₃)
    (hec₂_le : Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) ≤ e₃)
    (w₀ : T.Fam (Idx.pts (NIx 𝒯₁ 𝒩₁ n) n))
    (hw₀_occ : ∀ x, T.Occupied (w₀ x))
    (hw₀n : ‖w₀‖ ≤ 2 * q)
    (hw₀_tl : ∀ s' : Finset (NIx 𝒯₁ 𝒩₁ n), ∑ x ∈ s', tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w₀ x) ^ 2 ≤
      (2 * q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2)
    (hexpo_one : ∀ (x : NIx 𝒯₁ 𝒩₁ n) (a : Fin n → Par), a ∈ smallM n (L ^ (2 * P.δ)) →
      T.Occupied (T.expoN (nbase x) L a (w₀ x)) ∧
      EnergiesIn (T.stepH (Fin n)) (Set.Iic b₂) (T.expoN (nbase x) L a (w₀ x)) ∧
      tw_tl Em (ownCells x.2.cell) (T.expoN (nbase x) L a (w₀ x)) ≤
        Real.exp (L ^ (1 / 25 : ℝ)) * tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w₀ x) +
        Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) * ‖w₀ x‖) :
    let y₀ := intOp T id (smallM n (L ^ (2 * P.δ))) (fun x => nbase x) L (blkF 𝒟 L Ψ) w₀
    ‖y₀‖ ≤ Bm * (2 * q) ∧
    (∀ y', T.Occupied (y₀ y')) ∧
    (∀ y', EnergiesIn (T.stepH (Fin n)) (Set.Iic b₂) (y₀ y')) ∧
    ∀ s' : Finset (NIx 𝒯₁ ℳ₂ n), ∑ y' ∈ s', tw_tl Em (ownCells y'.2.cell) (y₀ y') ^ 2 ≤ (Bm * (4 * q * e₃)) ^ 2 := by
  classical
  set ρ := L ^ (2 * P.δ)
  set Sm := smallM n ρ
  set G : NIx 𝒯₁ 𝒩₁ n → NIx 𝒯₁ ℳ₂ n → (Fin n → Pt) → ℂ := blkF 𝒟 L Ψ
  set y₀ := intOp T id Sm (fun x => nbase x) L G w₀
  have hy₀_spec := intOp_spec T hM id Sm L hBm0
    (fun x s' => (set_row hM Sm x s').trans hBm_le) (fun y' s' => (set_col hM Sm y' s').trans hBm_le)
  have hy₀n : ‖y₀‖ ≤ Bm * (2 * q) :=
    ((intOp T id Sm (fun x => nbase x) L G).le_of_opNorm_le hy₀_spec.1 w₀).trans
      (mul_le_mul_of_nonneg_left hw₀n hBm0)
  have hy₀_occ : ∀ y' : NIx 𝒯₁ ℳ₂ n, T.Occupied (ι := Fin n) (y₀ y') := fun y' => by
    change T.occ (ι := Fin n) (y₀ y') = (y₀ y')
    have h1 := (T.occ : T.HH (Fin n) →L[ℂ] T.HH (Fin n)).hasSum (hy₀_spec.2 w₀ y')
    refine h1.unique (HasSum.congr_fun (hy₀_spec.2 w₀ y') fun x => ?_)
    exact (mInt_occ T (hM.hat_integrable x y') id Sm (nbase x) L (w₀ x)).trans
      (congrArg (mInt T id Sm (G x y') (nbase x) L) (hw₀_occ x))
  have hy₀_E : ∀ y' : NIx 𝒯₁ ℳ₂ n, EnergiesIn (T.stepH (Fin n)) (Set.Iic b₂) (y₀ y') := fun y' g hg h0 => by
    have h1 := (cfc g (T.stepH (Fin n))).hasSum (hy₀_spec.2 w₀ y')
    refine h1.unique (HasSum.congr_fun hasSum_zero fun x => ?_)
    refine (mInt_comp (hM.hat_integrable x y') id Sm (nbase x) L (cfc g (T.stepH (Fin n))) (w₀ x)).trans ?_
    refine integral_eq_zero_of_ae ((ae_restrict_iff' (smallM_meas n ρ)).2 (Eventually.of_forall fun a ha => ?_))
    change hatF (G x y') a • (cfc g (T.stepH (Fin n)) (T.expoN (nbase x) L a (w₀ x))) = 0
    rw [(hexpo_one x a ha).2.1 g hg h0, smul_zero]
  let ε_x : NIx 𝒯₁ 𝒩₁ n → ℝ := fun x =>
    Real.exp (L ^ (1 / 25 : ℝ)) * tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w₀ x) +
    Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) * ‖w₀ x‖
  have hε_sq : ∀ s' : Finset (NIx 𝒯₁ 𝒩₁ n), ∑ x ∈ s', ε_x x ^ 2 ≤ (4 * q * e₃) ^ 2 := fun s' => by
    have k1 : ∀ x ∈ s', ε_x x ^ 2 ≤ 2 * (Real.exp (L ^ (1 / 25 : ℝ)) ^ 2 * tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w₀ x) ^ 2) +
        2 * (Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) ^ 2 * ‖w₀ x‖ ^ 2) := fun x _ =>
      (tw_sq_add _ _).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum k1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have l1 : Real.exp (L ^ (1 / 25 : ℝ)) ^ 2 * ∑ x ∈ s', tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w₀ x) ^ 2 ≤ 4 * (q * e₃) ^ 2 := by
      calc _ ≤ Real.exp (L ^ (1 / 25 : ℝ)) ^ 2 * (2 * q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2 :=
            mul_le_mul_of_nonneg_left (hw₀_tl s') (by positivity)
        _ = 4 * q ^ 2 * (Real.exp (L ^ (1 / 25 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2 := by ring
        _ ≤ 4 * q ^ 2 * e₃ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he25_le 2) (by positivity)
        _ = _ := by ring
    have l2 : Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) ^ 2 * ∑ x ∈ s', ‖w₀ x‖ ^ 2 ≤ 4 * (q * e₃) ^ 2 := by
      calc _ ≤ e₃ ^ 2 * (2 * q) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hec₂_le 2)
              ((fam_sum_sq_le w₀ s').trans (pow_le_pow_left₀ (norm_nonneg _) hw₀n 2)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = _ := by ring
    linarith
  let R_tl : ∀ y' : NIx 𝒯₁ ℳ₂ n, T.HH (Fin n) →L[ℂ] S.KK ω (Fin n) := fun y' =>
    (ContinuousLinearMap.id ℂ _ - S.KE ω (ownCells y'.2.cell)).comp (Em.emb (Fin n)).toContinuousLinearMap
  have hR_norm : ∀ (y' : NIx 𝒯₁ ℳ₂ n) (u' : T.HH (Fin n)), ‖R_tl y' u'‖ = tw_tl Em (ownCells y'.2.cell) u' := fun _ _ => rfl
  let d_tl : lp (fun _ : NIx 𝒯₁ ℳ₂ n => S.KK ω (Fin n)) 2 := ⟨fun y' => R_tl y' (y₀ y'), fam_mem (C := ‖y₀‖ ^ 2) fun s' =>
    (Finset.sum_le_sum fun y' _ => pow_le_pow_left₀ (norm_nonneg _) ((hR_norm y' _).trans_le (tw_tl_norm Em _ _)) 2).trans (fam_sum_sq_le y₀ s')⟩
  have hd_tl : ‖d_tl‖ ≤ Bm * (4 * q * e₃) := by
    refine vec_schur (fun x y' => R_tl y' (mInt T id Sm (G x y') (nbase x) L (w₀ x)))
      (fun x y' => ∫ a in Sm, ‖hatF (G x y') a‖) ε_x hBm0 (by positivity)
      (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
      (fun x s' => (set_row hM Sm x s').trans hBm_le)
      (fun y' s' => (set_col hM Sm y' s').trans hBm_le)
      (fun x => by dsimp [ε_x]; have := tw_tl_nonneg Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w₀ x); positivity)
      (fun x y' => ?_) hε_sq d_tl fun y' => (R_tl y').hasSum (hy₀_spec.2 w₀ y')
    by_cases hi : ids x.2 = ids y'.2
    · have hmc : R_tl y' (mInt T id Sm (G x y') (nbase x) L (w₀ x)) =
          ∫ a in Sm, hatF (G x y') a • R_tl y' (T.expoN (nbase x) L a (w₀ x)) :=
        mInt_comp (hM.hat_integrable x y') id Sm (nbase x) L (R_tl y') (w₀ x)
      refine (congrArg norm hmc).trans_le ?_
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le (((hM.hat_integrable x y').norm.mul_const (ε_x x)).integrableOn) ?_
      refine (ae_restrict_iff' (smallM_meas n ρ)).2 (Eventually.of_forall fun a ha => ?_)
      rw [norm_smul, hR_norm, ← cell_of_ids hi]
      exact mul_le_mul_of_nonneg_left (hexpo_one x a ha).2.2 (norm_nonneg _)
    · have ez : G x y' = fun _ => 0 := blkF_eq_zero 𝒟 hi
      have hms : mInt T id Sm (G x y') (nbase x) L (w₀ x) = 0 := by
        refine (mInt_spec T (hM.hat_integrable x y') id Sm (nbase x) L (w₀ x)).trans ?_
        simp only [ez, hatF_zero, zero_smul, integral_zero]
      refine (congrArg (fun u => ‖R_tl y' u‖) hms).trans_le ?_
      simp only [map_zero, norm_zero, ez, hatF_zero, integral_zero, zero_mul, le_rfl]
  refine ⟨hy₀n, hy₀_occ, hy₀_E, fun s' => ?_⟩
  exact (Finset.sum_le_sum fun _ _ => le_rfl).trans
    ((fam_sum_sq_le d_tl s').trans (pow_le_pow_left₀ (norm_nonneg _) hd_tl 2))

set_option maxHeartbeats 800000 in
/-- Core bound for `syn 𝒟 y₀ - syn 𝒟' y₀` via `tw_read` and `ends_sub_low`. -/
theorem syn_ends_core (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {P P' : CalcParam}
    (hm : P.m = T.m) (hm' : P'.m = T.m) (𝒟 : OpData P) (𝒟' : OpData P')
    {s A₀ B_M Mc L A q e₃ : ℝ} {N n : ℕ}
    (hA₀ : 1 ≤ A₀)
    (hsharp : ∀ (Y' η : ℝ), T.m ≤ Y' → 0 < η → η ≤ 1 / 2 →
      ∃ F ∈ Gevrey (A₀ / η) (T.m / 4) ((1 + η) * Y'),
        (∀ E, 0 ≤ F E ∧ F E ≤ 1) ∧ ∀ E, T.m / 2 ≤ E → E ≤ Y' → F E = 1)
    (hB_M0 : 0 ≤ B_M)
    (hends : ∀ (ι : Type) [Fintype ι] (δ : ℝ) (u : T.HH ι),
      0 ≤ δ → δ ≤ 1 → T.Occupied u →
      EnergiesIn (T.stepH ι) (Set.Iic (41 / 40 * min P.Y P'.Y + δ)) u →
      ‖𝒟.ends T ι u - 𝒟'.ends T ι u‖ ≤ B_M * δ ^ (100 * (N + 1)) * ‖u‖)
    (hMc0 : 0 ≤ Mc) (hL1 : 1 ≤ L) (hA : 0 ≤ A) (hq : 0 ≤ q) (he₃0 : 0 ≤ e₃)
    (h100 : max 100 (8 * (41 / 40 * min P.Y P'.Y) + 8) ≤ L ^ (1 / 100 : ℝ))
    (hsm1 : Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * L * e₃ ≤ L ^ (-(N : ℝ)))
    (herr_le : err L ≤ e₃)
    {𝒯₁ : Cutting} {J : Idx} {ℳ₂ : Lists 𝒯₁ J}
    (hT : TileE Em P.n₀ s A₀ (3 * (41 / 40 * min P.Y P'.Y)) L)
    (hfit₁ : CutFine 𝒯₁ s L L)
    (hcard₂ : ∀ z, ((ℳ₂ z).card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ)))
    (hn0 : 0 < n) (hn : n ≤ P.n₀) (hn' : n ≤ P'.n₀)
    (hb₂ : FrameB Em P.n₀ ℳ₂) (hb₂' : FrameB Em P'.n₀ ℳ₂) (hb₂m : FrameB Em (max P.n₀ P'.n₀) ℳ₂)
    (y₀ : lp (fun _ : NIx 𝒯₁ ℳ₂ n => T.HH (Fin n)) 2)
    (hy₀n : ‖y₀‖ ≤ 4 * Mc * A * q * L)
    (hy₀_occ : ∀ y', T.Occupied (y₀ y'))
    (hy₀_E : ∀ y', EnergiesIn (T.stepH (Fin n))
      (Set.Iic ((1 + L ^ (-(1 / 2) : ℝ)) * ((1 + L ^ (-(1 / 100 : ℝ))) * (41 / 40 * min P.Y P'.Y)))) (y₀ y'))
    (hy₀_tl : ∀ s' : Finset (NIx 𝒯₁ ℳ₂ n), ∑ y' ∈ s', tw_tl Em (ownCells y'.2.cell) (y₀ y') ^ 2 ≤
      (8 * Mc * A * q * L * e₃) ^ 2) :
    ‖syn Em 𝒟 hm hb₂ hn y₀ - syn Em 𝒟' hm' hb₂' hn' y₀‖ ≤
      (480 * Mc + 16 * B_M * (4 * (41 / 40 * min P.Y P'.Y)) ^ (100 * (N + 1)) * Mc) * A * q * L ^ (-(N : ℝ)) := by
  classical
  have hm0 := T.m_pos
  have hL0 : 0 < L := by linarith
  have hne_n : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  set E₀ := 41 / 40 * min P.Y P'.Y with hE₀
  have hmY : T.m ≤ min P.Y P'.Y := le_min (hm ▸ P.Y_large) (hm' ▸ P'.Y_large)
  have hE₀m : T.m ≤ E₀ := by rw [hE₀]; linarith
  have hE₀0 : 0 < E₀ := hm0.trans_le hE₀m
  set η := L ^ (-(1 / 100 : ℝ)) with hη
  have hη0 : 0 < η := by positivity
  have hη_le : η ≤ min (1 / 100) (1 / (8 * E₀ + 8)) := by
    rw [hη, Real.rpow_neg hL0.le]
    refine le_min ?_ ?_
    · nth_rw 2 [one_div]; exact inv_anti₀ (by norm_num) ((le_max_left _ _).trans h100)
    · rw [one_div (8 * E₀ + 8)]; exact inv_anti₀ (by positivity) ((le_max_right _ _).trans h100)
  have hη100 : η ≤ 1 / 100 := hη_le.trans (min_le_left _ _)
  have hηE : η ≤ 1 / (8 * E₀ + 8) := hη_le.trans (min_le_right _ _)
  set b₁ := (1 + η) * E₀
  set b₂ := (1 + L ^ (-(1 / 2) : ℝ)) * b₁
  have hb₂_m : T.m ≤ b₂ := by
    have k1 : 1 ≤ 1 + η := by linarith
    have k2 : 1 ≤ 1 + L ^ (-(1 / 2) : ℝ) := le_add_of_nonneg_right (by positivity)
    calc T.m ≤ E₀ := hE₀m
      _ ≤ b₁ := le_mul_of_one_le_left hE₀0.le k1
      _ ≤ b₂ := le_mul_of_one_le_left (by positivity) k2
  obtain ⟨F₃, hF₃g, hF₃01, hF₃1⟩ := hsharp b₂ η hb₂_m hη0 (hη100.trans (by norm_num))
  set b₃ := (1 + η) * b₂
  have hhalf_η : L ^ (-(1 / 2) : ℝ) ≤ η := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hb₃_sub : b₃ ≤ E₀ + 4 * E₀ * η := by
    have k1 : b₃ ≤ (1 + η) * ((1 + η) * ((1 + η) * E₀)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add le_rfl hhalf_η) (by positivity)) (by positivity)
    have k2 : (1 + η) * ((1 + η) * ((1 + η) * E₀)) = E₀ + (3 + 3 * η + η ^ 2) * E₀ * η := by ring
    have k3 : 3 + 3 * η + η ^ 2 ≤ 4 := by
      have : η ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hη0.le hη100 2
      linarith
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k3 hE₀0.le) hη0.le]
  have hb₃_3E : b₃ ≤ 3 * E₀ := hb₃_sub.trans (by linarith [mul_le_mul_of_nonneg_left hη100 hE₀0.le])
  have hCl₃ : Cl T.m A₀ L b₃ F₃ := by
    have eΛ : A₀ / η = A₀ * L ^ (1 / 100 : ℝ) := by rw [hη, Real.rpow_neg hL0.le, div_inv_eq_mul]
    have h1L : 1 ≤ A₀ * L ^ (1 / 100 : ℝ) := one_le_mul_of_one_le_of_one_le hA₀ (Real.one_le_rpow hL1 (by norm_num))
    exact ⟨⟨A₀ / η, by linarith, eΛ.le, hF₃g⟩, hF₃01⟩
  have hread : ∀ y' : NIx 𝒯₁ ℳ₂ n, ∃ u₁ : T.HH (J.ι y'.1),
      EnergiesIn (T.stepH (J.ι y'.1)) (Set.Iic b₃) u₁ ∧
      ‖Em.readH y'.2.fac y'.2.cell (y₀ y') - u₁‖ ≤ 8 * tw_tl Em (ownCells y'.2.cell) (y₀ y') + 2 * err L * ‖y₀ y'‖ := fun y' => by
    have hf3 : funOf F₃ (T.stepH (Fin n)) (y₀ y') = y₀ y' :=
      funOf_id (by positivity) hF₃g hF₃1 (hy₀_occ y') (hy₀_E y')
    obtain ⟨u₁, hu₁E, hu₁d⟩ := tw_read Em hIn hω hL0 (hT.names y'.2 hfit₁ hn) hCl₃ hb₃_3E hf3
    refine ⟨u₁, hu₁E, ?_⟩
    have e1 : Em.readH y'.2.fac y'.2.cell (y₀ y') - u₁ =
        Em.back (J.ι y'.1) (S.Kread ω y'.2.fac (ownCells y'.2.cell) (Em.emb _ (y₀ y')) - Em.emb _ u₁) := by
      rw [map_sub, back_emb, readH_apply]
    rw [e1]
    exact (back_norm Em _).trans hu₁d
  choose y₁ hy₁E hy₁d using hread
  set δ_L := 4 * E₀ * η with hδ_L
  have hδ_L0 : 0 ≤ δ_L := by positivity
  have hδ_L1 : δ_L ≤ 1 := by
    have : 4 * E₀ < 8 * E₀ + 8 := by linarith
    calc 4 * E₀ * η ≤ 4 * E₀ * (1 / (8 * E₀ + 8)) := mul_le_mul_of_nonneg_left hηE (by positivity)
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hδ_pow : δ_L ^ (100 * (N + 1)) * L = (4 * E₀) ^ (100 * (N + 1)) * L ^ (-(N : ℝ)) := by
    rw [hδ_L, mul_pow, mul_assoc]
    congr 1
    have e1 : η ^ (100 * (N + 1)) = L ^ (-((N + 1 : ℕ) : ℝ)) := by
      rw [hη, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1; push_cast; ring
    rw [e1]
    nth_rw 2 [← Real.rpow_one L]
    rw [← Real.rpow_add hL0]
    congr 1; push_cast; ring
  set C₁ := 160 * Mc * A * q * L ^ (-(N : ℝ)) with hC₁
  set C₂ := 8 * B_M * (4 * E₀) ^ (100 * (N + 1)) * Mc * A * q * L ^ (-(N : ℝ)) with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  set S_fn : ∀ z : J.W, T.HH (J.ι z) := fun z =>
    ((n.factorial : ℂ)⁻¹) • ∑ q' : Names 𝒯₁ (ℳ₂ z) n, Em.readH q'.fac q'.cell (T.occ (y₀ ⟨z, q'⟩))
  set U_fn : ∀ z : J.W, T.HH (J.ι z) := fun z =>
    T.occ (((n.factorial : ℂ)⁻¹) • ∑ q' : Names 𝒯₁ (ℳ₂ z) n, y₁ ⟨z, q'⟩)
  have hSU_one : ∀ z : J.W, ‖T.occ (S_fn z) - U_fn z‖ ^ 2 ≤
      Real.exp (2 * P.n₀ * L ^ (1 / 40 : ℝ)) * ∑ q' : Names 𝒯₁ (ℳ₂ z) n,
        (128 * tw_tl Em (ownCells q'.cell) (y₀ ⟨z, q'⟩) ^ 2 + 8 * err L ^ 2 * ‖y₀ ⟨z, q'⟩‖ ^ 2) := fun z => by
    have e1 : T.occ (S_fn z) - U_fn z = T.occ (((n.factorial : ℂ)⁻¹) •
        ∑ q' : Names 𝒯₁ (ℳ₂ z) n, (Em.readH q'.fac q'.cell (y₀ ⟨z, q'⟩) - y₁ ⟨z, q'⟩)) := by
      dsimp [S_fn, U_fn]
      have esum : ∑ q' : Names 𝒯₁ (ℳ₂ z) n, Em.readH q'.fac q'.cell (T.occ (y₀ ⟨z, q'⟩)) =
          ∑ q' : Names 𝒯₁ (ℳ₂ z) n, Em.readH q'.fac q'.cell (y₀ ⟨z, q'⟩) :=
        Finset.sum_congr rfl fun q' _ => congrArg (Em.readH q'.fac q'.cell) (hy₀_occ ⟨z, q'⟩)
      rw [esum, ← map_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    have hf1 : ((n.factorial : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast n.factorial_pos)
    have k1 : ‖T.occ (S_fn z) - U_fn z‖ ≤ ∑ q' : Names 𝒯₁ (ℳ₂ z) n,
        (8 * tw_tl Em (ownCells q'.cell) (y₀ ⟨z, q'⟩) + 2 * err L * ‖y₀ ⟨z, q'⟩‖) := by
      rw [e1, map_smul, norm_smul, norm_inv, Complex.norm_natCast]
      refine (mul_le_of_le_one_left (norm_nonneg _) hf1).trans ((occ_norm_le T _ _).trans ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q' _ => hy₁d ⟨z, q'⟩)
    have k2 := (pow_le_pow_left₀ (norm_nonneg _) k1 2).trans (sq_sum_le_card_sq Finset.univ _)
    rw [Finset.card_univ] at k2
    refine k2.trans (mul_le_mul (tw_card_le (hcard₂ z) hL0.le (by norm_num) hn)
      (Finset.sum_le_sum fun q' _ => (tw_sq_add _ _).trans (le_of_eq (by ring)))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hSU_sum : ∀ s' : Finset J.W, ∑ z ∈ s', ‖T.occ (S_fn z) - U_fn z‖ ^ 2 ≤ C₁ ^ 2 := fun s' => by
    let sig : Finset (NIx 𝒯₁ ℳ₂ n) := s'.sigma fun _ => Finset.univ
    have esig1 : ∑ z ∈ s', ∑ q' : Names 𝒯₁ (ℳ₂ z) n,
        (128 * tw_tl Em (ownCells q'.cell) (y₀ ⟨z, q'⟩) ^ 2 + 8 * err L ^ 2 * ‖y₀ ⟨z, q'⟩‖ ^ 2) =
        ∑ y' ∈ sig, (128 * tw_tl Em (ownCells y'.2.cell) (y₀ y') ^ 2 + 8 * err L ^ 2 * ‖y₀ y'‖ ^ 2) :=
      (Finset.sum_sigma s' (fun _ => Finset.univ)
        (fun y' : NIx 𝒯₁ ℳ₂ n => 128 * tw_tl Em (ownCells y'.2.cell) (y₀ y') ^ 2 + 8 * err L ^ 2 * ‖y₀ y'‖ ^ 2)).symm
    have esig2 : ∑ y' ∈ sig, (128 * tw_tl Em (ownCells y'.2.cell) (y₀ y') ^ 2 + 8 * err L ^ 2 * ‖y₀ y'‖ ^ 2) =
        128 * (∑ y' ∈ sig, tw_tl Em (ownCells y'.2.cell) (y₀ y') ^ 2) +
        8 * err L ^ 2 * (∑ y' ∈ sig, ‖y₀ y'‖ ^ 2) :=
      Finset.sum_add_distrib.trans
        (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)
    refine (Finset.sum_le_sum fun z _ => hSU_one z).trans ?_
    refine (le_of_eq ((Finset.mul_sum _ _ _).symm.trans (congrArg _ (esig1.trans esig2)))).trans ?_
    have p1 := hy₀_tl sig
    have p2 : err L ^ 2 * ∑ y' ∈ sig, ‖y₀ y'‖ ^ 2 ≤ e₃ ^ 2 * (4 * Mc * A * q * L) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (err_pos L).le herr_le 2)
        ((fam_sum_sq_le y₀ sig).trans (pow_le_pow_left₀ (norm_nonneg _) hy₀n 2))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have p4 : Real.exp (2 * P.n₀ * L ^ (1 / 40 : ℝ)) = Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have p5 : (Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * L * e₃) ^ 2 ≤ (L ^ (-(N : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsm1 2
    calc Real.exp (2 * P.n₀ * L ^ (1 / 40 : ℝ)) *
          (128 * ∑ y' ∈ sig, tw_tl Em (ownCells y'.2.cell) (y₀ y') ^ 2 + 8 * err L ^ 2 * ∑ y' ∈ sig, ‖y₀ y'‖ ^ 2)
        ≤ Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) ^ 2 * (128 * (8 * Mc * A * q * L * e₃) ^ 2 + 8 * (e₃ ^ 2 * (4 * Mc * A * q * L) ^ 2)) := by
          rw [p4]
          have p2' : 8 * err L ^ 2 * ∑ y' ∈ sig, ‖y₀ y'‖ ^ 2 ≤ 8 * (e₃ ^ 2 * (4 * Mc * A * q * L) ^ 2) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left p2 (by norm_num)
          exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left p1 (by norm_num)) p2') (by positivity)
      _ = 8320 * (Mc * A * q) ^ 2 * (Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * L * e₃) ^ 2 := by ring
      _ ≤ 25600 * (Mc * A * q) ^ 2 * (Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * L * e₃) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (sq_nonneg _)
      _ ≤ 25600 * (Mc * A * q) ^ 2 * (L ^ (-(N : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left p5 (by positivity)
      _ = C₁ ^ 2 := by rw [hC₁]; ring
  have hS_sum : ∀ s' : Finset J.W, ∑ z ∈ s', (if Fintype.card (J.ι z) ≤ max P.n₀ P'.n₀ then ‖T.occ (S_fn z)‖ ^ 2 else 0) ≤
      2 * (4 * Mc * A * q * L) ^ 2 := fun s' => by
    have k1 : ∀ z ∈ s', (if Fintype.card (J.ι z) ≤ max P.n₀ P'.n₀ then ‖T.occ (S_fn z)‖ ^ 2 else 0) ≤
        2 * ∑ q' : Names 𝒯₁ (ℳ₂ z) n, ‖y₀ ⟨z, q'⟩‖ ^ 2 := fun z _ => by
      split_ifs with hcz
      · refine (pow_le_pow_left₀ (norm_nonneg _) (occ_norm_le T _ _) 2).trans ?_
        dsimp [S_fn]
        rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
        have hf1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
        have hff : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_left (by positivity) hf1
        have hs1 := hb₂m.synth n (hn.trans (le_max_left _ _)) z hcz (fun q' => T.occ (y₀ ⟨z, q'⟩)) fun q' => occupied_occ T _ _
        have hs2 : ∑ q' : Names 𝒯₁ (ℳ₂ z) n, ‖T.occ (y₀ ⟨z, q'⟩)‖ ^ 2 ≤ ∑ q' : Names 𝒯₁ (ℳ₂ z) n, ‖y₀ ⟨z, q'⟩‖ ^ 2 :=
          Finset.sum_le_sum fun q' _ => pow_le_pow_left₀ (norm_nonneg _) (occ_norm_le T _ _) 2
        have hS0 : 0 ≤ ∑ q' : Names 𝒯₁ (ℳ₂ z) n, ‖y₀ ⟨z, q'⟩‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc _ ≤ 2 * n.factorial * ∑ q', ‖y₀ ⟨z, q'⟩‖ ^ 2 := hs1.trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
          _ ≤ 2 * (n.factorial : ℝ) ^ 2 * ∑ q', ‖y₀ ⟨z, q'⟩‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hff (by norm_num)) hS0
          _ = (n.factorial : ℝ) ^ 2 * (2 * ∑ q', ‖y₀ ⟨z, q'⟩‖ ^ 2) := by ring
      · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    let sig : Finset (NIx 𝒯₁ ℳ₂ n) := s'.sigma fun _ => Finset.univ
    have esig : ∑ z ∈ s', ∑ q' : Names 𝒯₁ (ℳ₂ z) n, ‖y₀ ⟨z, q'⟩‖ ^ 2 = ∑ y' ∈ sig, ‖y₀ y'‖ ^ 2 :=
      (Finset.sum_sigma s' (fun _ => Finset.univ) (fun y' : NIx 𝒯₁ ℳ₂ n => ‖y₀ y'‖ ^ 2)).symm
    calc ∑ z ∈ s', (if Fintype.card (J.ι z) ≤ max P.n₀ P'.n₀ then ‖T.occ (S_fn z)‖ ^ 2 else 0)
        ≤ ∑ z ∈ s', 2 * ∑ q' : Names 𝒯₁ (ℳ₂ z) n, ‖y₀ ⟨z, q'⟩‖ ^ 2 := Finset.sum_le_sum k1
      _ = 2 * ∑ z ∈ s', ∑ q' : Names 𝒯₁ (ℳ₂ z) n, ‖y₀ ⟨z, q'⟩‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = 2 * ∑ y' ∈ sig, ‖y₀ y'‖ ^ 2 := congrArg (2 * ·) esig
      _ ≤ 2 * (4 * Mc * A * q * L) ^ 2 :=
          mul_le_mul_of_nonneg_left ((fam_sum_sq_le y₀ sig).trans (pow_le_pow_left₀ (norm_nonneg _) hy₀n 2)) (by norm_num)
  refine fam_norm_le (by positivity) fun s' => ?_
  have hone : ∀ z ∈ s', ‖(syn Em 𝒟 hm hb₂ hn y₀ - syn Em 𝒟' hm' hb₂' hn' y₀) z‖ ^ 2 ≤
      8 * ‖T.occ (S_fn z) - U_fn z‖ ^ 2 +
      (4 * (B_M * δ_L ^ (100 * (N + 1))) ^ 2) * (if Fintype.card (J.ι z) ≤ max P.n₀ P'.n₀ then ‖T.occ (S_fn z)‖ ^ 2 else 0) +
      (4 * (B_M * δ_L ^ (100 * (N + 1))) ^ 2) * ‖T.occ (S_fn z) - U_fn z‖ ^ 2 := fun z _ => by
    have hsub_z : (syn Em 𝒟 hm hb₂ hn y₀ - syn Em 𝒟' hm' hb₂' hn' y₀) z =
        (((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ q' : Names 𝒯₁ (ℳ₂ z) n, Em.readH q'.fac q'.cell (T.occ (y₀ ⟨z, q'⟩)))) -
        (((n.factorial : ℂ)⁻¹) • 𝒟'.ends T (J.ι z) (∑ q' : Names 𝒯₁ (ℳ₂ z) n, Em.readH q'.fac q'.cell (T.occ (y₀ ⟨z, q'⟩)))) :=
      congrFun (lp.coeFn_sub (syn Em 𝒟 hm hb₂ hn y₀) (syn Em 𝒟' hm' hb₂' hn' y₀)) z
    rw [congrArg norm hsub_z]
    by_cases hcz : Fintype.card (J.ι z) ≤ max P.n₀ P'.n₀
    · rw [ite_eq_left hcz]
      have e1 : (((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ q' : Names 𝒯₁ (ℳ₂ z) n, Em.readH q'.fac q'.cell (T.occ (y₀ ⟨z, q'⟩)))) -
          (((n.factorial : ℂ)⁻¹) • 𝒟'.ends T (J.ι z) (∑ q' : Names 𝒯₁ (ℳ₂ z) n, Em.readH q'.fac q'.cell (T.occ (y₀ ⟨z, q'⟩)))) =
          𝒟.ends T (J.ι z) (T.occ (S_fn z) - U_fn z) - 𝒟'.ends T (J.ι z) (T.occ (S_fn z) - U_fn z) +
          (𝒟.ends T (J.ι z) (U_fn z) - 𝒟'.ends T (J.ι z) (U_fn z)) := by
        have ho1 : ∀ x : T.HH (J.ι z), 𝒟.ends T (J.ι z) (T.occ x) = 𝒟.ends T (J.ι z) x := fun x => by
          unfold OpData.ends; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, occ_occ_apply]
        have ho2 : ∀ x : T.HH (J.ι z), 𝒟'.ends T (J.ι z) (T.occ x) = 𝒟'.ends T (J.ι z) x := fun x => by
          unfold OpData.ends; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, occ_occ_apply]
        dsimp [S_fn]
        rw [← map_smul (𝒟.ends T (J.ι z)), ← map_smul (𝒟'.ends T (J.ι z)), ← ho1, ← ho2]
        simp only [map_sub]; abel
      rw [e1]
      have hUE : EnergiesIn (T.stepH (J.ι z)) (Set.Iic (E₀ + δ_L)) (U_fn z) :=
        energiesIn_mono (Set.Iic_subset_Iic.2 hb₃_sub)
          (occ_energies (energiesIn_smul _ (energiesIn_finsetSum Finset.univ _ fun q' _ => hy₁E ⟨z, q'⟩)))
      have k1 : ‖𝒟.ends T (J.ι z) (T.occ (S_fn z) - U_fn z) - 𝒟'.ends T (J.ι z) (T.occ (S_fn z) - U_fn z)‖ ≤
          2 * ‖T.occ (S_fn z) - U_fn z‖ := by
        refine (norm_sub_le _ _).trans ?_
        linarith [ends_norm_le 𝒟 (J.ι z) (T.occ (S_fn z) - U_fn z), ends_norm_le 𝒟' (J.ι z) (T.occ (S_fn z) - U_fn z)]
      have k2 : ‖𝒟.ends T (J.ι z) (U_fn z) - 𝒟'.ends T (J.ι z) (U_fn z)‖ ≤ B_M * δ_L ^ (100 * (N + 1)) * ‖U_fn z‖ :=
        hends (J.ι z) δ_L (U_fn z) hδ_L0 hδ_L1 (occupied_occ T _ _) hUE
      have k3 : ‖U_fn z‖ ^ 2 ≤ 2 * ‖T.occ (S_fn z)‖ ^ 2 + 2 * ‖T.occ (S_fn z) - U_fn z‖ ^ 2 := by
        have l1 : ‖U_fn z‖ ≤ ‖T.occ (S_fn z)‖ + ‖T.occ (S_fn z) - U_fn z‖ := by
          have := norm_sub_le (T.occ (S_fn z)) (T.occ (S_fn z) - U_fn z)
          rwa [sub_sub_cancel] at this
        exact (pow_le_pow_left₀ (norm_nonneg _) l1 2).trans (tw_sq_add _ _)
      have k4 := (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add k1 k2)) 2).trans (tw_sq_add _ _)
      have k5 : 2 * (B_M * δ_L ^ (100 * (N + 1)) * ‖U_fn z‖) ^ 2 ≤
          2 * (B_M * δ_L ^ (100 * (N + 1))) ^ 2 * (2 * ‖T.occ (S_fn z)‖ ^ 2 + 2 * ‖T.occ (S_fn z) - U_fn z‖ ^ 2) := by
        rw [mul_pow (B_M * _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left k3 (by positivity)
      exact (k4.trans (add_le_add (le_of_eq (by ring : 2 * (2 * ‖T.occ (S_fn z) - U_fn z‖) ^ 2 = 8 * ‖T.occ (S_fn z) - U_fn z‖ ^ 2)) k5)).trans (le_of_eq (by ring))
    · have hP : P.n₀ < Fintype.card (J.ι z) := lt_of_le_of_lt (le_max_left _ _) (not_le.1 hcz)
      have hP' : P'.n₀ < Fintype.card (J.ι z) := lt_of_le_of_lt (le_max_right _ _) (not_le.1 hcz)
      rw [ends_zero 𝒟 _ hm hP, ends_zero 𝒟' _ hm' hP']
      simp only [zero_apply, smul_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have u1 := hSU_sum s'
  have u2 := hS_sum s'
  have u3 : B_M * δ_L ^ (100 * (N + 1)) * (4 * Mc * A * q * L) = C₂ / 2 := by
    calc B_M * δ_L ^ (100 * (N + 1)) * (4 * Mc * A * q * L)
        = 4 * B_M * Mc * A * q * (δ_L ^ (100 * (N + 1)) * L) := by ring
      _ = 4 * B_M * Mc * A * q * ((4 * E₀) ^ (100 * (N + 1)) * L ^ (-(N : ℝ))) := by rw [hδ_pow]
      _ = C₂ / 2 := by rw [hC₂]; ring
  have u4 : B_M * δ_L ^ (100 * (N + 1)) * C₁ ≤ C₂ / 2 := by
    have l2 : 160 * L ^ (-(N : ℝ)) ≤ 4 * L := by
      have : L ^ (-(N : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (neg_nonpos.2 (Nat.cast_nonneg N))
      have : (100 : ℝ) ≤ L := (le_trans (le_max_left 100 _) h100).trans (by
        calc L ^ (1 / 100 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          _ = L := Real.rpow_one L)
      linarith
    calc B_M * δ_L ^ (100 * (N + 1)) * C₁
        = B_M * δ_L ^ (100 * (N + 1)) * (Mc * A * q) * (160 * L ^ (-(N : ℝ))) := by rw [hC₁]; ring
      _ ≤ B_M * δ_L ^ (100 * (N + 1)) * (Mc * A * q) * (4 * L) :=
          mul_le_mul_of_nonneg_left l2 (by positivity)
      _ = C₂ / 2 := by rw [← u3]; ring
  have u5 : 4 * (B_M * δ_L ^ (100 * (N + 1))) ^ 2 * (2 * (4 * Mc * A * q * L) ^ 2) = 2 * C₂ ^ 2 := by
    have : (B_M * δ_L ^ (100 * (N + 1)) * (4 * Mc * A * q * L)) ^ 2 = (C₂ / 2) ^ 2 := by rw [u3]
    linarith
  have u6 : 4 * (B_M * δ_L ^ (100 * (N + 1))) ^ 2 * C₁ ^ 2 ≤ C₂ ^ 2 := by
    have : (B_M * δ_L ^ (100 * (N + 1)) * C₁) ^ 2 ≤ (C₂ / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) u4 2
    linarith
  have u7 : ((480 * Mc + 16 * B_M * (4 * E₀) ^ (100 * (N + 1)) * Mc) * A * q * L ^ (-(N : ℝ))) ^ 2 =
      (3 * C₁ + 2 * C₂) ^ 2 := by rw [hC₁, hC₂]; ring
  rw [u7]
  have g1 : 8 * ∑ x ∈ s', ‖T.occ (S_fn x) - U_fn x‖ ^ 2 ≤ 8 * C₁ ^ 2 :=
    mul_le_mul_of_nonneg_left u1 (by norm_num)
  have g2 : (4 * (B_M * δ_L ^ (100 * (N + 1))) ^ 2) *
      ∑ x ∈ s', (if Fintype.card (J.ι x) ≤ max P.n₀ P'.n₀ then ‖T.occ (S_fn x)‖ ^ 2 else 0) ≤ 2 * C₂ ^ 2 :=
    (mul_le_mul_of_nonneg_left u2 (by positivity)).trans (le_of_eq u5)
  have g3 : (4 * (B_M * δ_L ^ (100 * (N + 1))) ^ 2) * ∑ x ∈ s', ‖T.occ (S_fn x) - U_fn x‖ ^ 2 ≤ C₂ ^ 2 :=
    (mul_le_mul_of_nonneg_left u1 (by positivity)).trans u6
  have g4 : 8 * C₁ ^ 2 + 2 * C₂ ^ 2 + C₂ ^ 2 ≤ (3 * C₁ + 2 * C₂) ^ 2 := by
    have e1 : (3 * C₁ + 2 * C₂) ^ 2 - (8 * C₁ ^ 2 + 2 * C₂ ^ 2 + C₂ ^ 2) = C₁ ^ 2 + 12 * C₁ * C₂ + C₂ ^ 2 := by ring
    have e2 : 0 ≤ C₁ ^ 2 + 12 * C₁ * C₂ + C₂ ^ 2 := by positivity
    linarith
  exact (add_le_add (add_le_add g1 g2) g3).trans g4

set_option maxHeartbeats 800000 in
/-- **Synthesis with two different energy cutoffs** agrees on the image of a block applied to a state of energy `(1 + L^{-1/100}) · 41/40 min(Y, Y')`. -/
theorem syn_ends_eq (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {P P' : CalcParam}
    (hm : P.m = T.m) (hm' : P'.m = T.m) (𝒟 : OpData P) (𝒟' : OpData P') (K : ℕ → ℝ) (s : ℝ)
    (_hs : 0 < s) (_hsP : s ≤ P.ε₀) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯₁ : Cutting) (I J : Idx) (𝒩₁ : Lists 𝒯₁ I) (ℳ₂ : Lists 𝒯₁ J)
      (Ψ : Sym I J) (A q : ℝ) (n : ℕ) (hn : n ≤ P.n₀) (hn' : n ≤ P'.n₀)
      (hb₂ : FrameB Em P.n₀ ℳ₂) (hb₂' : FrameB Em P'.n₀ ℳ₂) (_hb₂m : FrameB Em (max P.n₀ P'.n₀) ℳ₂)
      (w : T.Fam (Idx.pts (NIx 𝒯₁ 𝒩₁ n) n)),
      CutFine 𝒯₁ s L L → (∀ z, ((ℳ₂ z).card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ))) →
      IsSym P K L A Ψ →
      IsState Em c L ((1 + L ^ (-(1 / 100 : ℝ))) * (41 / 40 * min P.Y P'.Y)) q (I := Idx.pts (NIx 𝒯₁ 𝒩₁ n) n) (fun x => innN x.2 (L ^ (1 / 4 : ℝ))) w →
        ‖syn Em 𝒟 hm hb₂ hn (blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟 L Ψ) w) -
          syn Em 𝒟' hm' hb₂' hn' (blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟 L Ψ) w)‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  classical
  have hm0 := T.m_pos
  have hδ := P.δ_pos
  set E₀ := 41 / 40 * min P.Y P'.Y with hE₀
  have hmY : T.m ≤ min P.Y P'.Y := le_min (hm ▸ P.Y_large) (hm' ▸ P'.Y_large)
  have hE₀m : T.m ≤ E₀ := by rw [hE₀]; linarith
  have hE₀0 : 0 < E₀ := hm0.trans_le hE₀m
  obtain ⟨Ka, hKa⟩ := exists_isBlk 𝒟 K P.n₀
  obtain ⟨Cn, hnorm⟩ := blk_apply (T := T) (P := P) Ka P.n₀
  obtain ⟨N', Ct, hCt, htail⟩ := tail_num hδ P.n₀ N (growth_le P)
  obtain ⟨c₂, L_exp, hc₂, hexpo⟩ := expo_state Em hIn hω (2 * E₀) P.n₀ P.δ hδ (delta_le P)
  obtain ⟨A₀, hA₀, hsharp⟩ := exists_sharp T.m hm0
  obtain ⟨B_M, hB_M0, hends⟩ := ends_sub_low 𝒟 𝒟' hm hm' (100 * (N + 1))
  set R := radB P Ka with hR
  set Tc : ℝ := ∑ m ∈ Finset.range (P.n₀ + 1), tailC R Ka m N' with hTc
  set Mc : ℝ := ∑ m ∈ Finset.range (P.n₀ + 1), massC R Ka m with hMc
  have hTc0 : 0 ≤ Tc := Finset.sum_nonneg fun m _ => tailC_nonneg _ _ _ _
  have hMc0 : 0 ≤ Mc := Finset.sum_nonneg fun m _ => massC_nonneg _ _ _
  set c₃ := min c c₂ / 2 with hc₃
  have hc₃0 : 0 < c₃ := by rw [hc₃]; positivity
  have hev := (ev_tileE Em hIn hω P.n₀ s A₀ (3 * E₀) (by linarith)).and
    ((eventually_ge_atTop (max L_exp 1)).and
    (((tendsto_rpow_atTop (show (0 : ℝ) < 2 * P.δ by positivity)).eventually_ge_atTop s).and
    (((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).eventually_ge_atTop (max 100 (8 * E₀ + 8))).and
    ((small_num 0 c hc N).and
    ((small_num P.n₀ c₃ hc₃0 N).and
    ((tw_ev_exp 1 1 (c - c₃) (1 / 20) (1 / 25) (by rw [hc₃]; linarith [min_le_left c c₂]) (by norm_num) (by norm_num)).and
    (ev_dom c₃ (1 / 11) (1 / 20) (by norm_num) (by norm_num))))))))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hev
  set C_tot : ℝ := 2 * Real.sqrt 2 * |Cn| + 4 * Real.sqrt 2 * Tc * Ct +
    480 * Mc + 16 * B_M * (4 * E₀) ^ (100 * (N + 1)) * Mc with hC_tot
  refine ⟨C_tot, L₀, fun L hL 𝒯₁ I J 𝒩₁ ℳ₂ Ψ A q n hn hn' hb₂ hb₂' hb₂m w hfit₁ hcard₂ hΨ hw => ?_⟩
  obtain ⟨hT, hLmax, hsL, h100, hsm0, hsm1, hexp25, herr3⟩ := hL₀ L hL
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hLmax
  have hLexp : L_exp ≤ L := (le_max_left _ _).trans hLmax
  have hL0 : 0 < L := by linarith
  have hA : 0 ≤ A := hΨ.amp
  have hq : 0 ≤ q := tw_state_nonneg Em hw
  have hpow0 : 0 ≤ L ^ (-(N : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    rw [syn_ends_zero Em hm hm' 𝒟 𝒟' hL1 hΨ hn hn' hb₂ hb₂' w, sub_self, norm_zero]
    have : 0 ≤ C_tot := by rw [hC_tot]; positivity
    positivity
  set η := L ^ (-(1 / 100 : ℝ)) with hη
  have hη100 : η ≤ 1 / 100 := by
    rw [hη, Real.rpow_neg hL0.le]
    nth_rw 2 [one_div]
    exact inv_anti₀ (by norm_num) ((le_max_left _ _).trans h100)
  set b₁ := (1 + η) * E₀ with hb₁def
  have hb₁_le : b₁ ≤ 2 * E₀ := by dsimp [b₁]; linarith [mul_le_mul_of_nonneg_right hη100 hE₀0.le]
  obtain ⟨w₀, hw₀, hww₀⟩ := tw_state_low Em hw
  have hw₀n : ‖w₀‖ ≤ 2 * q := by
    have k1 := norm_sub_le w (w - w₀)
    rw [sub_sub_cancel] at k1
    have k2 : Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have k3 := hww₀.trans (mul_le_of_le_one_right hq k2)
    linarith [hw.norm]
  have hw₀_tl : ∀ s' : Finset (NIx 𝒯₁ 𝒩₁ n), ∑ x ∈ s', tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w₀ x) ^ 2 ≤
      (2 * q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2 := fun s' => by
    have k1 : ∀ x ∈ s', tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w₀ x) ^ 2 ≤
        2 * tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w x) ^ 2 + 2 * ‖(w - w₀) x‖ ^ 2 := fun x _ => by
      have l1 : tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w₀ x) ≤
          tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w x) + ‖(w - w₀) x‖ := by
        have m1 := tw_tl_le Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w₀ x) (w x)
        have m2 : ‖w₀ x - w x‖ = ‖(w - w₀) x‖ :=
          (norm_sub_rev (w₀ x) (w x)).trans (congrArg norm (congrFun (lp.coeFn_sub w w₀) x).symm)
        exact m1.trans (add_le_add le_rfl (le_of_eq m2))
      exact (pow_le_pow_left₀ (tw_tl_nonneg Em _ _) l1 2).trans (tw_sq_add _ _)
    refine (Finset.sum_le_sum k1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have l2 := tw_state_tail Em hw s'
    have l3 := (fam_sum_sq_le (w - w₀) s').trans (pow_le_pow_left₀ (norm_nonneg _) hww₀ 2)
    exact (add_le_add (mul_le_mul_of_nonneg_left l2 (by norm_num))
      (mul_le_mul_of_nonneg_left l3 (by norm_num))).trans (le_of_eq (by ring))
  set G : NIx 𝒯₁ 𝒩₁ n → NIx 𝒯₁ ℳ₂ n → (Fin n → Pt) → ℂ := blkF 𝒟 L Ψ with hGdef
  have hB : IsBlk P Ka L A (fun x => nbase x) (fun y => nbase y) G := hKa L A 𝒯₁ I J 𝒩₁ ℳ₂ Ψ n hL1 hn hΨ
  have hM : IsMat R Ka (L ^ P.δ) A (fun x => nbase x) (fun y => nbase y) G := hB.mat
  have hmem_n : n ∈ Finset.range (P.n₀ + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hn)
  set Bm := Mc * A * (2 * L) with hBm
  have hBm0 : 0 ≤ Bm := by positivity
  have hBm_le : massC R Ka n * A * (L ^ P.δ) ^ (5 * n) ≤ Bm := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hA) (lam_le hδ (growth_le P) hL1 le_rfl (by linarith) hn) (by positivity) (by positivity)
    exact Finset.single_le_sum (f := fun m => massC R Ka m) (fun m _ => massC_nonneg _ _ _) hmem_n
  set ρ := L ^ (2 * P.δ) with hρ
  have hρ0 : 0 < ρ := by positivity
  set Sm := smallM n ρ with hSm
  set y_diff := blkOp T (fun x => nbase x) L G (w - w₀) with hy_diff
  set y_lg := intOp T id Smᶜ (fun x => nbase x) L G w₀ with hy_lg
  set y₀ := intOp T id Sm (fun x => nbase x) L G w₀ with hy₀
  have hsplit : blkOp T (fun x => nbase x) L G w = y_diff + y_lg + y₀ := by
    have e1 : blkOp T (fun x => nbase x) L G w = y_diff + blkOp T (fun x => nbase x) L G w₀ := by
      rw [hy_diff, ← map_add, sub_add_cancel]
    have e2 : blkOp T (fun x => nbase x) L G w₀ = y₀ + y_lg := by
      have s1 := (intOp_spec T hM id Sm L hBm0 (fun x s' => (set_row hM Sm x s').trans hBm_le) (fun y s' => (set_col hM Sm y s').trans hBm_le)).2 w₀
      have s2 := (intOp_spec T hM id Smᶜ L hBm0 (fun x s' => (set_row hM Smᶜ x s').trans hBm_le) (fun y s' => (set_col hM Smᶜ y s').trans hBm_le)).2 w₀
      have s3 := (blk_apply_aux T hM (L := L)).2 w₀
      refine lp.ext (funext fun y' => ?_)
      rw [(s3 y').2, lp.coeFn_add, Pi.add_apply]
      refine Eq.trans (tsum_congr fun x => ?_) ((s1 y').add (s2 y')).tsum_eq
      exact (quant_spec T (hM.hat_integrable x y') (nbase x) L _).trans (mInt_split T (hM.hat_integrable x y') id ρ (nbase x) L _)
    rw [e1, e2]; abel
  have hsynD : ∀ u', ‖syn Em 𝒟 hm hb₂ hn u'‖ ≤ Real.sqrt 2 * ‖u'‖ := fun u' =>
    (syn Em 𝒟 hm hb₂ hn).le_of_opNorm_le (syn_norm Em 𝒟 hm hb₂ hn) u'
  have hsynD' : ∀ u', ‖syn Em 𝒟' hm' hb₂' hn' u'‖ ≤ Real.sqrt 2 * ‖u'‖ := fun u' =>
    (syn Em 𝒟' hm' hb₂' hn').le_of_opNorm_le (syn_norm Em 𝒟' hm' hb₂' hn') u'
  have b_diff : ‖y_diff‖ ≤ |Cn| * A * q * L ^ (-(N : ℝ)) := by
    have k1 := (hnorm L hL1 _ _ n _ _ _ A hn hB).1
    have k2 : L ^ (5 * (P.n₀ : ℝ) * P.δ) ≤ L := by
      calc _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [growth_le P])
        _ = L := Real.rpow_one L
    have k3 := hsm0.2
    rw [zero_mul, Real.exp_zero, one_mul] at k3
    calc ‖y_diff‖ ≤ (Cn * A * L ^ (5 * (P.n₀ : ℝ) * P.δ)) * ‖w - w₀‖ :=
          (blkOp T (fun x => nbase x) L G).le_of_opNorm_le k1 _
      _ ≤ (|Cn| * A * L) * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hA) k2 (by positivity) (by positivity)) hww₀ (norm_nonneg _) (by positivity)
      _ = |Cn| * A * q * (L * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k3 (by positivity)
  have b_lg : ‖y_lg‖ ≤ 2 * Tc * Ct * A * q * L ^ (-(N : ℝ)) := by
    have htc : tailC R Ka n N' * A * (L ^ P.δ / ρ) ^ N' * (L ^ P.δ) ^ (5 * n) ≤ Tc * A * (Ct * L ^ (-(N : ℝ))) := by
      rw [mul_assoc (tailC R Ka n N' * A)]
      refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hA) (htail L L hL1 le_rfl (by linarith) n hn) (by positivity) (by positivity)
      exact Finset.single_le_sum (f := fun m => tailC R Ka m N') (fun m _ => tailC_nonneg _ _ _ _) hmem_n
    have k1 := (intOp_spec T hM id Smᶜ L (B := Tc * A * (Ct * L ^ (-(N : ℝ)))) (by positivity)
      (fun x s' => (tail_row hM N' hρ0 x s').trans htc) (fun y' s' => (tail_col hM N' hρ0 y' s').trans htc)).1
    calc ‖y_lg‖ ≤ (Tc * A * (Ct * L ^ (-(N : ℝ)))) * ‖w₀‖ := (intOp T id Smᶜ (fun x => nbase x) L G).le_of_opNorm_le k1 w₀
      _ ≤ (Tc * A * (Ct * L ^ (-(N : ℝ)))) * (2 * q) := mul_le_mul_of_nonneg_left hw₀n (by positivity)
      _ = _ := by ring
  set b₂ := (1 + L ^ (-(1 / 2) : ℝ)) * b₁ with hb₂def
  have hsL' : s * L ≤ L ^ (1 + 2 * P.δ) := by
    rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left hsL hL0.le
  have hexpo_one : ∀ (x : NIx 𝒯₁ 𝒩₁ n) (a : Fin n → Par), a ∈ Sm →
      T.Occupied (T.expoN (nbase x) L a (w₀ x)) ∧
      EnergiesIn (T.stepH (Fin n)) (Set.Iic b₂) (T.expoN (nbase x) L a (w₀ x)) ∧
      tw_tl Em (ownCells x.2.cell) (T.expoN (nbase x) L a (w₀ x)) ≤
        Real.exp (L ^ (1 / 25 : ℝ)) * tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w₀ x) +
        Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) * ‖w₀ x‖ := fun x a ha => by
    have hball : innN x.2 (L ^ (1 / 4 : ℝ)) ⊆ balls (nbase x) (fun _ => L ^ (1 + 2 * P.δ)) := fun u hu => by
      have k1 : u ∈ ownCells x.2.cell := innN_sub x.2 (by positivity) hu
      have k2 : dist u.2 (nbase x u.1) ≤ s * L := hfit₁.small (x.2.1 u.1).2 k1
      exact k2.trans hsL'
    have hsub : IsingCompleteness.nbhd (L ^ (1 / 4 : ℝ)) (innN x.2 (L ^ (1 / 4 : ℝ))) ⊆ ownCells x.2.cell := by
      rintro u ⟨z, hz, hzu⟩
      exact hz u.2 (by rw [dist_comm]; exact hzu)
    have h1 := hexpo L hLexp (Fin n) (innN x.2 (L ^ (1 / 4 : ℝ))) (nbase x) a (w₀ x)
      (tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) (w₀ x)) b₁ ((Fintype.card_fin n).trans_le hn) ha hball (hw₀ x).1 hb₁_le (hw₀ x).2 le_rfl
    exact ⟨h1.1, h1.2.1, (tw_tl_mono Em hsub _).trans h1.2.2⟩
  set e₃ := Real.exp (-(c₃ * L ^ (1 / 20 : ℝ))) with he₃
  have he25_le : Real.exp (L ^ (1 / 25 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ e₃ := by
    have k1 := hexp25.2
    rw [one_mul, one_mul] at k1
    have k2 : e₃ * Real.exp (-((c - c₃) * L ^ (1 / 20 : ℝ))) = Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by
      rw [he₃, ← Real.exp_add]; congr 1; ring
    rw [← k2]
    calc Real.exp (L ^ (1 / 25 : ℝ)) * (e₃ * Real.exp (-((c - c₃) * L ^ (1 / 20 : ℝ))))
        = e₃ * (Real.exp (L ^ (1 / 25 : ℝ)) * Real.exp (-((c - c₃) * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ e₃ * 1 := mul_le_mul_of_nonneg_left k1 (Real.exp_pos _).le
      _ = e₃ := mul_one _
  have hec₂_le : Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) ≤ e₃ :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by rw [hc₃]; linarith [min_le_right c c₂]) (by positivity)))
  have herr_le : err L ≤ e₃ :=
    Real.exp_le_exp.2 (neg_le_neg (le_trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_nonneg hL1]) hc₃0.le) herr3.2))
  obtain ⟨hy₀n_raw, hy₀_occ, hy₀_E, hy₀_tl_raw⟩ :=
    intOp_small_tails Em 𝒟 hM hBm0 hBm_le hq (Real.exp_pos _).le he25_le hec₂_le w₀ (fun x => (hw₀ x).1) hw₀n hw₀_tl hexpo_one
  have hy₀n : ‖y₀‖ ≤ 4 * Mc * A * q * L := hy₀n_raw.trans (le_of_eq (by rw [hBm]; ring))
  have hy₀_tl : ∀ s' : Finset (NIx 𝒯₁ ℳ₂ n), ∑ y' ∈ s', tw_tl Em (ownCells y'.2.cell) (y₀ y') ^ 2 ≤ (8 * Mc * A * q * L * e₃) ^ 2 :=
    fun s' => (hy₀_tl_raw s').trans (le_of_eq (by rw [hBm]; ring))
  have b_y₀ := syn_ends_core Em hIn hω hm hm' 𝒟 𝒟' hA₀ hsharp hB_M0 hends hMc0 hL1 hA hq (Real.exp_pos _).le
    h100 hsm1.2 herr_le hT hfit₁ hcard₂ hn0 hn hn' hb₂ hb₂' hb₂m y₀ hy₀n hy₀_occ hy₀_E hy₀_tl
  rw [hsplit]
  have edec : syn Em 𝒟 hm hb₂ hn (y_diff + y_lg + y₀) - syn Em 𝒟' hm' hb₂' hn' (y_diff + y_lg + y₀) =
      (syn Em 𝒟 hm hb₂ hn y_diff - syn Em 𝒟' hm' hb₂' hn' y_diff) +
      (syn Em 𝒟 hm hb₂ hn y_lg - syn Em 𝒟' hm' hb₂' hn' y_lg) +
      (syn Em 𝒟 hm hb₂ hn y₀ - syn Em 𝒟' hm' hb₂' hn' y₀) := by simp only [map_add]; abel
  rw [edec]
  have d1 : ‖syn Em 𝒟 hm hb₂ hn y_diff - syn Em 𝒟' hm' hb₂' hn' y_diff‖ ≤ 2 * Real.sqrt 2 * |Cn| * A * q * L ^ (-(N : ℝ)) := by
    refine (norm_sub_le _ _).trans ((add_le_add (hsynD y_diff) (hsynD' y_diff)).trans ?_)
    have := mul_le_mul_of_nonneg_left b_diff (show 0 ≤ 2 * Real.sqrt 2 by positivity)
    linarith
  have d2 : ‖syn Em 𝒟 hm hb₂ hn y_lg - syn Em 𝒟' hm' hb₂' hn' y_lg‖ ≤ 4 * Real.sqrt 2 * Tc * Ct * A * q * L ^ (-(N : ℝ)) := by
    refine (norm_sub_le _ _).trans ((add_le_add (hsynD y_lg) (hsynD' y_lg)).trans ?_)
    have := mul_le_mul_of_nonneg_left b_lg (show 0 ≤ 2 * Real.sqrt 2 by positivity)
    linarith
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add d1 d2)) b_y₀).trans (le_of_eq ?_))
  rw [hC_tot]; ring

/-! ### Comparison of the two refined operators -/

/-- The energy cutoff `𝒟.ends` acts as the identity on occupied vectors with energies at most `41/40 P.Y`. -/
theorem ends_id_eq {P : CalcParam} (𝒟 : OpData P) (hm : P.m = T.m) {ι : Type} [Fintype ι] {Y' : ℝ}
    (hY : Y' ≤ 41 / 40 * P.Y) {y : T.HH ι} (ho : T.Occupied y) (hE : EnergiesIn (T.stepH ι) (Set.Iic Y') y) :
    𝒟.ends T ι y = y := by
  unfold OpData.ends ScalingLimit.ecut
  rw [ContinuousLinearMap.comp_apply, show T.occ y = y from ho]
  split_ifs with h
  · rfl
  · have : Nonempty ι := not_isEmpty_iff.1 h
    obtain ⟨Λ, hΛ⟩ := 𝒟.φ_gevrey
    exact funOf_id (by linarith [P.m_pos]) hΛ (fun E h1 h2 => 𝒟.φ_one E (by rw [hm]; exact h1) (h2.trans hY)) ho hE

/-- Cutoffs `F` that reproduce both `𝒟.ends` and `𝒟'.ends` on the low-energy approximant `u`, in both energy regimes. -/
theorem exists_ends_cut {P P' : CalcParam} (hm : P.m = T.m) (hm' : P'.m = T.m) (𝒟 : OpData P) (𝒟' : OpData P') :
    let P₀ := minParam P P' (hm.trans hm'.symm)
    ∃ A₁ L_cut : ℝ, 1 ≤ A₁ ∧ 1 ≤ L_cut ∧ ∀ L ≥ L_cut, ∀ E : ℝ,
      (E = 41 / 40 * P₀.Y ∨ 𝒟.φ = 𝒟'.φ ∧ E = 21 / 20 * P₀.Y) →
      ∃ (F : ℝ → ℝ) (b' : ℝ), Cl T.m A₁ L b' F ∧ 0 ≤ b' ∧ b' ≤ 21 / 20 * P₀.Y ∧
        (b' = (1 + L ^ (-(1 / 100 : ℝ))) * (41 / 40 * P₀.Y) ∨ 𝒟.φ = 𝒟'.φ) ∧
        ∀ (ι : Type) [Fintype ι], Nonempty ι → ∀ y : T.HH ι, T.Occupied y → EnergiesIn (T.stepH ι) (Set.Iic E) y →
          𝒟.ends T ι y = funOf F (T.stepH ι) y ∧ 𝒟'.ends T ι y = funOf F (T.stepH ι) y := by
  intro P₀
  have hm0 := T.m_pos
  have hY₀ : T.m ≤ P₀.Y := le_min (hm ▸ P.Y_large) (hm' ▸ P'.Y_large)
  have hP₀Y : 0 < P₀.Y := hm0.trans_le hY₀
  obtain ⟨A₀, hA₀, hsharp⟩ := exists_sharp T.m hm0
  obtain ⟨Λ, hΛ⟩ := 𝒟.φ_gevrey
  set A₁ := max A₀ (max 1 Λ) with hA₁
  obtain ⟨L_cut, hLc⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).eventually_ge_atTop 100).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨A₁, max L_cut 1, le_max_of_le_left hA₀, le_max_right _ _, fun L hL E hE => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have h100 : 100 ≤ L ^ (1 / 100 : ℝ) := (hLc L ((le_max_left _ _).trans hL)).1
  rcases hE with rfl | ⟨hφ, rfl⟩
  · set E₀ := 41 / 40 * P₀.Y
    set η := L ^ (-(1 / 100 : ℝ))
    have hη0 : 0 < η := by positivity
    have hη100 : η ≤ 1 / 100 := by
      change L ^ (-(1 / 100 : ℝ)) ≤ 1 / 100
      rw [Real.rpow_neg hL0.le]
      nth_rw 2 [one_div]
      exact inv_anti₀ (by norm_num) h100
    obtain ⟨F, hFg, hF01, hF1⟩ := hsharp E₀ η (by dsimp [E₀]; linarith) hη0 (hη100.trans (by norm_num))
    have eΛ : A₀ / η = A₀ * L ^ (1 / 100 : ℝ) := by dsimp [η]; rw [Real.rpow_neg hL0.le, div_inv_eq_mul]
    have hCl : Cl T.m A₁ L ((1 + η) * E₀) F :=
      ⟨⟨A₀ / η, by rw [eΛ]; exact one_le_mul_of_one_le_of_one_le hA₀ (Real.one_le_rpow hL1 (by norm_num)),
        eΛ.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), hFg⟩, hF01⟩
    refine ⟨F, (1 + η) * E₀, hCl, by positivity, ?_, Or.inl rfl, fun ι _ hι y ho hy => ?_⟩
    · dsimp [E₀]; linarith [mul_le_mul_of_nonneg_right hη100 (show 0 ≤ 41 / 40 * P₀.Y by linarith)]
    · have := hι
      have e1 : 𝒟.ends T ι y = y := ends_id_eq 𝒟 hm (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) ho hy
      have e2 : 𝒟'.ends T ι y = y := ends_id_eq 𝒟' hm' (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) ho hy
      have e3 : funOf F (T.stepH ι) y = y := funOf_id (by positivity) hFg hF1 ho hy
      rw [e1, e2, e3]; exact ⟨rfl, rfl⟩
  · obtain ⟨Λ', hΛ'⟩ := 𝒟'.φ_gevrey
    have hΛ0 : 0 ≤ Λ := by
      have := hΛ.2.2 0 0
      simpa using (abs_nonneg _).trans this
    have hGev : 𝒟.φ ∈ Gevrey (max 1 Λ) (T.m / 4) (21 / 20 * P₀.Y) := by
      refine ⟨hΛ.1, fun x hx => ?_, fun k x => ?_⟩
      · have m1 := hΛ.2.1 hx
        have hx' : x ∈ tsupport 𝒟'.φ := hφ ▸ hx
        have m2 := hΛ'.2.1 hx'
        exact ⟨by rw [← hm]; exact m1.1, by
          change x ≤ 21 / 20 * min P.Y P'.Y
          rw [mul_min_of_nonneg _ _ (by norm_num)]
          exact le_min m1.2 m2.2⟩
      · exact (hΛ.2.2 k x).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hΛ0 (le_max_right _ _) (k + 1)) (by positivity))
    have hCl : Cl T.m A₁ L (21 / 20 * P₀.Y) 𝒟.φ :=
      ⟨⟨max 1 Λ, le_max_left _ _, (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hL1 (by norm_num))), hGev⟩, 𝒟.φ_range⟩
    refine ⟨𝒟.φ, 21 / 20 * P₀.Y, hCl, by positivity, le_rfl, Or.inr hφ, fun ι _ hι y ho _ => ?_⟩
    have hne : ¬ IsEmpty ι := not_isEmpty_iff.2 hι
    have e1 : 𝒟.ends T ι y = funOf 𝒟.φ (T.stepH ι) y := by
      unfold OpData.ends ScalingLimit.ecut
      rw [ContinuousLinearMap.comp_apply, show T.occ y = y from ho, ite_eq_right hne]
    have e2 : 𝒟'.ends T ι y = funOf 𝒟.φ (T.stepH ι) y := by
      unfold OpData.ends ScalingLimit.ecut
      rw [ContinuousLinearMap.comp_apply, show T.occ y = y from ho, ite_eq_right hne, ← hφ]
    exact ⟨e1, e2⟩

set_option maxHeartbeats 1600000 in
/-- **The refined operators on the common pieces agree** for both sets of parameters and cutoffs. -/
theorem fineOp_eq (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {P P' : CalcParam}
    (hm : P.m = T.m) (hm' : P'.m = T.m) (𝒟 : OpData P) (𝒟' : OpData P')
    {C_chg C_chg' : ℝ}
    (hchg : C_chg = (cutoff_change Em hIn hω P hm).choose)
    (hchg' : C_chg' = (cutoff_change Em hIn hω P' hm').choose)
    (hκ : C_chg * (4 * 𝒟.ε₁) ≤ 𝒟.κ / 2) (hκ' : C_chg' * (2 * 𝒟'.ε₁) ≤ 𝒟'.κ / 2)
    (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    let P₀ := minParam P P' (hm.trans hm'.symm)
    let s := min (4 * 𝒟.ε₁) (2 * 𝒟'.ε₁)
    ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯₁ : Cutting) (I J : Idx) (𝒩₁ : Lists 𝒯₁ I) (ℳ₂ : Lists 𝒯₁ J)
      (Ψ : Sym I J) (A q E : ℝ) (v u : T.Fam I)
      (hb₁ : FrameB Em P.n₀ 𝒩₁) (hb₂ : FrameB Em P.n₀ ℳ₂)
      (hb₁' : FrameB Em P'.n₀ 𝒩₁) (hb₂' : FrameB Em P'.n₀ ℳ₂)
      (_hb₂m : FrameB Em (max P.n₀ P'.n₀) ℳ₂),
      CutFine 𝒯₁ s L L →
      (∀ w, ((𝒩₁ w).card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ))) →
      (∀ z, ((ℳ₂ z).card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ))) →
      IsSym P K L A Ψ → IsSym P' K L A Ψ →
      (E = 41 / 40 * P₀.Y ∨ 𝒟.φ = 𝒟'.φ ∧ E = 21 / 20 * P₀.Y) →
      (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (I.ι w)) (Set.Iic E) (u w)) →
      FSt Em c L q 𝒯₁ 𝒩₁ v u →
        ‖fineOp Em 𝒟 hm hb₁ hb₂ L (fun _ => blkF 𝒟 L Ψ) v -
          fineOp Em 𝒟' hm' hb₁' hb₂' L (fun _ => blkF 𝒟' L Ψ) v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  classical
  intro P₀ s
  have hm0 := T.m_pos
  have h₀m : P₀.m = T.m := hm
  have hY₀ : 0 < P₀.Y := lt_min (Y_pos P) (Y_pos P')
  have hs0 : 0 < s := lt_min (by linarith [𝒟.ε₁_pos]) (by linarith [𝒟'.ε₁_pos])
  have hsP : s ≤ P.ε₀ := (min_le_left _ _).trans (by
    have : 0 ≤ 𝒟.κ * (1 + 1 / P.m) := by have := 𝒟.κ_pos; have := P.m_pos; positivity
    linarith [𝒟.small, 𝒟.ε₁_pos])
  have hsP' : s ≤ P'.ε₀ := (min_le_right _ _).trans (by
    have : 0 ≤ 𝒟'.κ * (1 + 1 / P'.m) := by have := 𝒟'.κ_pos; have := P'.m_pos; positivity
    linarith [𝒟'.small, 𝒟'.ε₁_pos])
  have hsP₀ : s ≤ P₀.ε₀ := le_min hsP hsP'
  -- cutoffs for `ends`
  obtain ⟨A₁, L_cut, hA₁, hLc1, hcutF⟩ := exists_ends_cut (T := T) hm hm' 𝒟 𝒟'
  -- `fine_state` for `𝒟` and `𝒟'`
  have hstD := fine_state Em 𝒟 hIn hω hm s A₁ (21 / 20 * P.Y) (by rw [← hm]; linarith [P.Y_large]) c hc
  have hstD' := fine_state Em 𝒟' hIn hω hm' s A₁ (21 / 20 * P'.Y) (by rw [← hm']; linarith [P'.Y_large]) c hc
  -- 3-step `cutoff_change`
  have hcP := (cutoff_change Em hIn hω P hm).choose_spec
  have hcP' := (cutoff_change Em hIn hω P' hm').choose_spec
  obtain ⟨C₀, hC₀1, hcP₀⟩ := cutoff_change Em hIn hω P₀ h₀m
  rw [← hchg] at hcP
  rw [← hchg'] at hcP'
  set κ_big := 2 * max (max C_chg C_chg') C₀ * s + 1 with hκ_big
  have hκ_big0 : 0 < κ_big := by have := hcP.1; positivity
  obtain ⟨P₂, hm₂, hY₂, hδ₂, 𝒟₂, h𝒟₂κ⟩ := exists_big P κ_big hκ_big0
  obtain ⟨P₂', hm₂', hY₂', hδ₂', 𝒟₂', h𝒟₂'κ⟩ := exists_big P' κ_big hκ_big0
  have hκ1 : C_chg * s ≤ 𝒟.κ / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith [hcP.1])).trans hκ
  have hκ2 : C_chg * s ≤ 𝒟₂.κ / 2 := by
    rw [h𝒟₂κ, hκ_big]
    have : C_chg ≤ max (max C_chg C_chg') C₀ := (le_max_left _ _).trans (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right this hs0.le]
  have hκ3 : C₀ * s ≤ 𝒟₂.κ / 2 := by
    rw [h𝒟₂κ, hκ_big]
    have : C₀ ≤ max (max C_chg C_chg') C₀ := le_max_right _ _
    linarith [mul_le_mul_of_nonneg_right this hs0.le]
  have hκ4 : C₀ * s ≤ 𝒟₂'.κ / 2 := by
    rw [h𝒟₂'κ, hκ_big]
    have : C₀ ≤ max (max C_chg C_chg') C₀ := le_max_right _ _
    linarith [mul_le_mul_of_nonneg_right this hs0.le]
  have hκ5 : C_chg' * s ≤ 𝒟₂'.κ / 2 := by
    rw [h𝒟₂'κ, hκ_big]
    have : C_chg' ≤ max (max C_chg C_chg') C₀ := (le_max_right _ _).trans (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right this hs0.le]
  have hκ6 : C_chg' * s ≤ 𝒟'.κ / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith [hcP'.1])).trans hκ'
  obtain ⟨Cc₁, Lc₁, hcc₁⟩ := hcP.2 P P P P₂ 𝒟 𝒟₂ hm hm rfl rfl rfl hm₂ hY₂ hδ₂ le_rfl le_rfl le_rfl le_rfl K s hs0 hsP hsP hsP hκ1 hκ2 (c / 2) (by positivity) N
  obtain ⟨Cc₂, Lc₂, hcc₂⟩ := hcP₀ P P' P₂ P₂' 𝒟₂ 𝒟₂' hm hm' hm₂ hY₂ hδ₂ hm₂' hY₂' hδ₂' (min_le_left _ _) (min_le_right _ _) (le_max_left _ _) (le_max_right _ _) K s hs0 hsP hsP' hsP₀ hκ3 hκ4 (c / 2) (by positivity) N
  obtain ⟨Cc₃, Lc₃, hcc₃⟩ := hcP'.2 P' P' P₂' P' 𝒟₂' 𝒟' hm' hm' hm₂' hY₂' hδ₂' rfl rfl rfl le_rfl le_rfl le_rfl le_rfl K s hs0 hsP' hsP' hsP' hκ5 hκ6 (c / 2) (by positivity) N
  -- `cut_energy` for `n > P₀.n₀` on both sides
  obtain ⟨Kb, hKb⟩ := exists_isBlk 𝒟 K P.n₀
  obtain ⟨Kb', hKb'⟩ := exists_isBlk 𝒟' K P'.n₀
  choose gL hgL hgLc hgL1 hgL0 using fun n => exists_eg hY₀ (radB P Kb) n
  choose gR hgR hgRc hgR1 hgR0 using fun n => exists_eg hY₀ (radB P' Kb') n
  obtain ⟨CeL, LeL, hceL⟩ := cut_energy Em hIn hω (P := P) (P₀ := P₀) hm rfl (min_le_left _ _) Kb s hs0 hsP hsP₀ gL (fun n => ⟨hgL n, hgLc n⟩) hgL1 (c / 2) (by positivity) N
  obtain ⟨CeR, LeR, hceR⟩ := cut_energy Em hIn hω (P := P') (P₀ := P₀) hm' (hm.trans hm'.symm) (min_le_right _ _) Kb' s hs0 hsP' hsP₀ gR (fun n => ⟨hgR n, hgRc n⟩) hgR1 (c / 2) (by positivity) N
  -- `blk_apply` for `ana 𝒟 - ana 𝒟'`
  obtain ⟨Cn', hnorm'⟩ := blk_apply (T := T) (P := P') Kb' P'.n₀
  -- `syn_ends_eq` for `syn 𝒟 - syn 𝒟'`
  obtain ⟨Csyn, Lsyn, hsyn_eq⟩ := syn_ends_eq Em hIn hω hm hm' 𝒟 𝒟' K s hs0 hsP (c := c / 2) (by positivity) N
  obtain ⟨L_ev, hLev⟩ := eventually_atTop.1 (hstD.and (hstD'.and (small_num 0 c hc N)))
  set M₀ := max P.n₀ P'.n₀ with hM₀
  set fM := Real.sqrt (2 * M₀.factorial) with hfM
  have hfP : Real.sqrt (2 * P.n₀.factorial) ≤ fM :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le (le_max_left P.n₀ P'.n₀)) (by norm_num))
  have hfP' : Real.sqrt (2 * P'.n₀.factorial) ≤ fM :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le (le_max_right P.n₀ P'.n₀)) (by norm_num))
  set C_one : ℝ := |Csyn| * fM + Real.sqrt 2 * ((|Cc₁| + |Cc₂| + |Cc₃|) * fM) +
    Real.sqrt 2 * (|Cn'| * (2 * fM)) + Real.sqrt 2 * (|CeL| + |CeR|) * fM with hC_one
  refine ⟨(M₀ + 1) * C_one, max (max (max L_cut L_ev) (max Lc₁ (max Lc₂ Lc₃))) (max (max LeL LeR) Lsyn),
    fun L hL 𝒯₁ I J 𝒩₁ ℳ₂ Ψ A q E v u hb₁ hb₂ hb₁' hb₂' hb₂m hfit₁ hc𝒩₁ hcℳ₂ hΨ hΨ' hE hu hfst => ?_⟩
  have hL_cut : L_cut ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hL_ev : L_ev ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hL_c1 : Lc₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
  have hL_c2 : Lc₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hL)))
  have hL_c3 : Lc₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hL)))
  have hL_eL : LeL ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  have hL_eR : LeR ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  have hL_syn : Lsyn ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨hstD_L, hstD'_L, hL1, hsm0⟩ := hLev L hL_ev
  have hL0 : 0 < L := by linarith
  have hA : 0 ≤ A := hΨ.amp
  have hq : 0 ≤ q := hfst.size
  have hpow0 : 0 ≤ L ^ (-(N : ℝ)) := by positivity
  obtain ⟨F, b', hClF, hb'0, hb'₀, hcase, hendsF⟩ := hcutF L hL_cut E hE
  -- the parts are states
  have hstL : ∀ (n : ℕ) (hn : n ≤ P.n₀),
      IsState Em (c / 2) L b' (fM * q) (I := Idx.pts (NIx 𝒯₁ 𝒩₁ n) n) (fun x => innN x.2 (L ^ (1 / 4 : ℝ))) (ana Em 𝒟 hm hb₁ hn v) := fun n hn =>
    tw_state_mono Em (hstD_L 𝒯₁ I 𝒩₁ hb₁ n hn q b' F v u hfit₁ hc𝒩₁ hfst hClF
      (hb'₀.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))) hb'0
      fun w hw => (hendsF (I.ι w) hw (u w) (hu w).1 (hu w).2).1)
      hL0.le le_rfl le_rfl (mul_le_mul_of_nonneg_right hfP hq) fun _ => subset_rfl
  have hstL_pt : ∀ (n : ℕ) (hn : n ≤ P.n₀),
      IsState Em (c / 2) L (21 / 20 * P₀.Y) (fM * q) (ptReg (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) (s * L)) (ana Em 𝒟 hm hb₁ hn v) := fun n hn =>
    tw_state_mono Em (hstL n hn) hL0.le le_rfl hb'₀ le_rfl fun x y hy =>
      hfit₁.small (x.2.1 y.1).2 (innN_sub x.2 (by positivity) hy)
  have hstR_pt : ∀ (n : ℕ) (hn' : n ≤ P'.n₀),
      IsState Em (c / 2) L (21 / 20 * P₀.Y) (fM * q) (ptReg (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) (s * L)) (ana Em 𝒟' hm' hb₁' hn' v) := fun n hn' =>
    tw_state_mono Em (hstD'_L 𝒯₁ I 𝒩₁ hb₁' n hn' q b' F v u hfit₁ hc𝒩₁ hfst hClF
      (hb'₀.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))) hb'0
      fun w hw => (hendsF (I.ι w) hw (u w) (hu w).1 (hu w).2).2)
      hL0.le le_rfl hb'₀ (mul_le_mul_of_nonneg_right hfP' hq) fun x y hy =>
      hfit₁.small (x.2.1 y.1).2 (innN_sub x.2 (by positivity) hy)
  -- rewrite both `fineOp`s as sums over `Finset.range (M₀ + 1)`
  let termL : ℕ → T.Fam J := fun n =>
    if hn : n ≤ P.n₀ then syn Em 𝒟 hm hb₂ hn (blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟 L Ψ) (ana Em 𝒟 hm hb₁ hn v)) else 0
  let termR : ℕ → T.Fam J := fun n =>
    if hn' : n ≤ P'.n₀ then syn Em 𝒟' hm' hb₂' hn' (blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟' L Ψ) (ana Em 𝒟' hm' hb₁' hn' v)) else 0
  have efL : fineOp Em 𝒟 hm hb₁ hb₂ L (fun _ => blkF 𝒟 L Ψ) v = ∑ n ∈ Finset.range (M₀ + 1), termL n := by
    unfold fineOp
    have e1 : ∑ n : Fin (P.n₀ + 1), syn Em 𝒟 hm hb₂ (Nat.lt_succ_iff.1 n.2)
        (blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟 L Ψ) (ana Em 𝒟 hm hb₁ (Nat.lt_succ_iff.1 n.2) v)) =
        ∑ n : Fin (P.n₀ + 1), termL n :=
      Finset.sum_congr rfl fun n _ => by dsimp only [termL]; rw [dite_eq_left (Nat.lt_succ_iff.1 n.2)]
    rw [e1, sum_fin_range]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left P.n₀ P'.n₀))) fun n _ hn =>
      dite_eq_right fun hle => hn (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  have efR : fineOp Em 𝒟' hm' hb₁' hb₂' L (fun _ => blkF 𝒟' L Ψ) v = ∑ n ∈ Finset.range (M₀ + 1), termR n := by
    unfold fineOp
    have e1 : ∑ n : Fin (P'.n₀ + 1), syn Em 𝒟' hm' hb₂' (Nat.lt_succ_iff.1 n.2)
        (blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟' L Ψ) (ana Em 𝒟' hm' hb₁' (Nat.lt_succ_iff.1 n.2) v)) =
        ∑ n : Fin (P'.n₀ + 1), termR n :=
      Finset.sum_congr rfl fun n _ => by dsimp only [termR]; rw [dite_eq_left (Nat.lt_succ_iff.1 n.2)]
    rw [e1, sum_fin_range]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right P.n₀ P'.n₀))) fun n _ hn =>
      dite_eq_right fun hle => hn (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  rw [efL, efR, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn_mem => (?_ : ‖termL n - termR n‖ ≤ C_one * A * q * L ^ (-(N : ℝ)))).trans
    (le_of_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring)))
  have hC_one0 : 0 ≤ C_one := by rw [hC_one]; positivity
  have hsynD : ∀ (hn : n ≤ P.n₀) u', ‖syn Em 𝒟 hm hb₂ hn u'‖ ≤ Real.sqrt 2 * ‖u'‖ := fun hn u' =>
    (syn Em 𝒟 hm hb₂ hn).le_of_opNorm_le (syn_norm Em 𝒟 hm hb₂ hn) u'
  have hsynD' : ∀ (hn' : n ≤ P'.n₀) u', ‖syn Em 𝒟' hm' hb₂' hn' u'‖ ≤ Real.sqrt 2 * ‖u'‖ := fun hn' u' =>
    (syn Em 𝒟' hm' hb₂' hn').le_of_opNorm_le (syn_norm Em 𝒟' hm' hb₂' hn') u'
  by_cases hn_min : n ≤ min P.n₀ P'.n₀
  · have hn : n ≤ P.n₀ := hn_min.trans (min_le_left _ _)
    have hn' : n ≤ P'.n₀ := hn_min.trans (min_le_right _ _)
    dsimp [termL, termR]
    rw [dite_eq_left hn, dite_eq_left hn']
    set wL := ana Em 𝒟 hm hb₁ hn v
    set wR := ana Em 𝒟' hm' hb₁' hn' v
    set yL := blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟 L Ψ) wL
    set yM := blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟' L Ψ) wL
    set yR := blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟' L Ψ) wR
    -- 1. `syn 𝒟 yL - syn 𝒟' yL`
    have b1 : ‖syn Em 𝒟 hm hb₂ hn yL - syn Em 𝒟' hm' hb₂' hn' yL‖ ≤ |Csyn| * fM * A * q * L ^ (-(N : ℝ)) := by
      rcases hcase with hb'_eq | hφ
      · have hw_eq : IsState Em (c / 2) L ((1 + L ^ (-(1 / 100 : ℝ))) * (41 / 40 * min P.Y P'.Y)) (fM * q)
            (I := Idx.pts (NIx 𝒯₁ 𝒩₁ n) n) (fun x => innN x.2 (L ^ (1 / 4 : ℝ))) wL := by
          have : b' = (1 + L ^ (-(1 / 100 : ℝ))) * (41 / 40 * min P.Y P'.Y) := hb'_eq
          rw [← this]; exact hstL n hn
        refine (hsyn_eq L hL_syn 𝒯₁ I J 𝒩₁ ℳ₂ Ψ A (fM * q) n hn hn' hb₂ hb₂' hb₂m wL hfit₁ hcℳ₂ hΨ hw_eq).trans ?_
        calc Csyn * A * (fM * q) * L ^ (-(N : ℝ)) ≤ |Csyn| * A * (fM * q) * L ^ (-(N : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (by positivity)) hpow0
          _ = _ := by ring
      · have heq : syn Em 𝒟 hm hb₂ hn yL = syn Em 𝒟' hm' hb₂' hn' yL := by
          refine lp.ext (funext fun z => ?_)
          rw [syn_apply, syn_apply]
          have : 𝒟.ends T (J.ι z) = 𝒟'.ends T (J.ι z) := by unfold OpData.ends; rw [hφ]
          rw [this]
        rw [heq, sub_self, norm_zero]; positivity
    -- 2. `syn 𝒟' (yL - yM)` via 3-step `cutoff_change`
    have b2 : ‖syn Em 𝒟' hm' hb₂' hn' yL - syn Em 𝒟' hm' hb₂' hn' yM‖ ≤
        Real.sqrt 2 * ((|Cc₁| + |Cc₂| + |Cc₃|) * fM) * A * q * L ^ (-(N : ℝ)) := by
      rw [← map_sub]
      refine (hsynD' hn' _).trans ?_
      set y₂ := blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟₂ L Ψ) wL
      set y₂' := blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟₂' L Ψ) wL
      have c1 := hcc₁ L hL_c1 𝒯₁ I J 𝒩₁ ℳ₂ Ψ A (fM * q) n wL hn hn hΨ hΨ
        (tw_state_mono Em (hstL_pt n hn) hL0.le le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) le_rfl fun _ => subset_rfl)
      have c2 := hcc₂ L hL_c2 𝒯₁ I J 𝒩₁ ℳ₂ Ψ A (fM * q) n wL hn hn' hΨ hΨ' (hstL_pt n hn)
      have c3 := hcc₃ L hL_c3 𝒯₁ I J 𝒩₁ ℳ₂ Ψ A (fM * q) n wL hn' hn' hΨ' hΨ'
        (tw_state_mono Em (hstL_pt n hn) hL0.le le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) le_rfl fun _ => subset_rfl)
      have ed : yL - yM = (yL - y₂) + (y₂ - y₂') + (y₂' - yM) := by abel
      rw [ed]
      have csum : ‖(yL - y₂) + (y₂ - y₂') + (y₂' - yM)‖ ≤ ((|Cc₁| + |Cc₂| + |Cc₃|) * fM) * A * q * L ^ (-(N : ℝ)) := by
        refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add c1 c2)) c3)).trans ?_
        have a1 : Cc₁ ≤ |Cc₁| := le_abs_self _
        have a2 : Cc₂ ≤ |Cc₂| := le_abs_self _
        have a3 : Cc₃ ≤ |Cc₃| := le_abs_self _
        have factor : 0 ≤ fM * A * q * L ^ (-(N : ℝ)) := by positivity
        calc Cc₁ * A * (fM * q) * L ^ (-(N : ℝ)) + Cc₂ * A * (fM * q) * L ^ (-(N : ℝ)) + Cc₃ * A * (fM * q) * L ^ (-(N : ℝ))
            = (Cc₁ + Cc₂ + Cc₃) * (fM * A * q * L ^ (-(N : ℝ))) := by ring
          _ ≤ (|Cc₁| + |Cc₂| + |Cc₃|) * (fM * A * q * L ^ (-(N : ℝ))) := mul_le_mul_of_nonneg_right (by linarith) factor
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_left csum (Real.sqrt_nonneg 2)).trans (le_of_eq (by ring))
    -- 3. `syn 𝒟' (yM - yR)` via `wL - wR`
    have b3 : ‖syn Em 𝒟' hm' hb₂' hn' yM - syn Em 𝒟' hm' hb₂' hn' yR‖ ≤
        Real.sqrt 2 * (|Cn'| * (2 * fM)) * A * q * L ^ (-(N : ℝ)) := by
      rw [← map_sub]
      refine (hsynD' hn' _).trans ?_
      have ey : yM - yR = blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟' L Ψ) (wL - wR) := by
        dsimp [yM, yR]; rw [← map_sub]
      rw [ey]
      have hana_u : ana Em 𝒟 hm hb₁ hn u = ana Em 𝒟' hm' hb₁' hn' u := by
        refine lp.ext (funext fun (x : NIx 𝒯₁ 𝒩₁ n) => ?_)
        change Em.part x.2.fac x.2.cell (𝒟.ends T (I.ι x.1) (u x.1)) =
          Em.part x.2.fac x.2.cell (𝒟'.ends T (I.ι x.1) (u x.1))
        rcases isEmpty_or_nonempty (I.ι x.1) with hι | hι
        · have e1 : 𝒟.ends T (I.ι x.1) = T.occ := by
            unfold OpData.ends ScalingLimit.ecut; rw [ite_eq_left hι, ContinuousLinearMap.id_comp]
          have e2 : 𝒟'.ends T (I.ι x.1) = T.occ := by
            unfold OpData.ends ScalingLimit.ecut; rw [ite_eq_left hι, ContinuousLinearMap.id_comp]
          rw [e1, e2]
        · obtain ⟨e1, e2⟩ := hendsF (I.ι x.1) hι (u x.1) (hu x.1).1 (hu x.1).2
          rw [e1, e2]
      have ew : wL - wR = ana Em 𝒟 hm hb₁ hn (v - u) - ana Em 𝒟' hm' hb₁' hn' (v - u) := by
        dsimp [wL, wR]; rw [map_sub, map_sub, hana_u]; abel
      have hw_norm : ‖wL - wR‖ ≤ 2 * fM * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by
        rw [ew]
        have hfn : Real.sqrt (2 * n.factorial) ≤ fM :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le (hn.trans (le_max_left P.n₀ P'.n₀))) (by norm_num))
        have n1 := ((ana Em 𝒟 hm hb₁ hn).le_of_opNorm_le (ana_norm Em 𝒟 hm hb₁ hn) (v - u)).trans
          (mul_le_mul hfn hfst.near (norm_nonneg _) (by positivity))
        have n2 := ((ana Em 𝒟' hm' hb₁' hn').le_of_opNorm_le (ana_norm Em 𝒟' hm' hb₁' hn') (v - u)).trans
          (mul_le_mul hfn hfst.near (norm_nonneg _) (by positivity))
        refine (norm_sub_le _ _).trans ((add_le_add n1 n2).trans (le_of_eq (by ring)))
      have hB' := hKb' L A 𝒯₁ I J 𝒩₁ ℳ₂ Ψ n hL1 hn' hΨ'
      have k1 := (hnorm' L hL1 _ _ n _ _ _ A hn' hB').1
      have k2 : L ^ (5 * (P'.n₀ : ℝ) * P'.δ) ≤ L := by
        calc _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [growth_le P'])
          _ = L := Real.rpow_one L
      have k3 := hsm0
      rw [zero_mul, Real.exp_zero, one_mul] at k3
      have k4 : ‖blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟' L Ψ (𝒩' := ℳ₂)) (wL - wR)‖ ≤
          (|Cn'| * (2 * fM)) * A * q * L ^ (-(N : ℝ)) := by
        calc _ ≤ (Cn' * A * L ^ (5 * (P'.n₀ : ℝ) * P'.δ)) * ‖wL - wR‖ :=
              (blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟' L Ψ (𝒩' := ℳ₂))).le_of_opNorm_le k1 _
          _ ≤ (|Cn'| * A * L) * (2 * fM * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ))))) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hA) k2 (by positivity) (by positivity))
                hw_norm (norm_nonneg _) (by positivity)
          _ = (|Cn'| * (2 * fM)) * A * q * (L * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left k3 (by positivity)
      exact (mul_le_mul_of_nonneg_left k4 (Real.sqrt_nonneg 2)).trans (le_of_eq (by ring))
    have ed : syn Em 𝒟 hm hb₂ hn yL - syn Em 𝒟' hm' hb₂' hn' yR =
        (syn Em 𝒟 hm hb₂ hn yL - syn Em 𝒟' hm' hb₂' hn' yL) +
        (syn Em 𝒟' hm' hb₂' hn' yL - syn Em 𝒟' hm' hb₂' hn' yM) +
        (syn Em 𝒟' hm' hb₂' hn' yM - syn Em 𝒟' hm' hb₂' hn' yR) := by abel
    rw [ed]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)).trans ?_
    have : 0 ≤ Real.sqrt 2 * (|CeL| + |CeR|) * fM * A * q * L ^ (-(N : ℝ)) := by positivity
    rw [hC_one]; linarith
  · -- `P₀.n₀ < n`: too many clusters for total energy `21/20 P₀.Y`
    have hn_gt : P₀.n₀ < n := by rw [minParam_n₀]; exact not_le.1 hn_min
    have h2Y : 2 * P₀.Y < (n : ℝ) * T.m := by
      have k1 : 2 * P₀.Y / P₀.m ≤ P₀.n₀ := Nat.le_ceil _
      rw [h₀m, div_le_iff₀ hm0] at k1
      have k2 : (P₀.n₀ : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn_gt
      have k3 := mul_le_mul_of_nonneg_right k2 hm0.le
      linarith
    have bL : ‖termL n‖ ≤ Real.sqrt 2 * |CeL| * fM * A * q * L ^ (-(N : ℝ)) := by
      dsimp [termL]
      split_ifs with hn
      · refine (hsynD hn _).trans ?_
        have hB := hKb L A 𝒯₁ I J 𝒩₁ ℳ₂ Ψ n hL1 hn hΨ
        have heg0 : (fun (x : NIx 𝒯₁ 𝒩₁ n) (y : NIx 𝒯₁ ℳ₂ n) l => gL n l * blkF 𝒟 L Ψ x y l) = fun _ _ _ => 0 := by
          funext x y l
          by_contra hne
          have h1 := left_ne_zero_of_mul hne
          have h2 := right_ne_zero_of_mul hne
          have hr := (hB.supp x y l h2).1
          have hsum1 : 5 / 6 * ((n : ℝ) * T.m) ≤ ∑ i : Fin n, (l i).1 := by
            have : ∑ _i : Fin n, (5 / 6 * T.m) ≤ ∑ i : Fin n, (l i).1 :=
              Finset.sum_le_sum fun i _ => by have := (hr.1 i).1; rw [hm] at this; linarith
            exact (le_of_eq (by simp; ring)).trans this
          have hsum2 : ∑ i : Fin n, (l i).1 < 29 / 25 * P₀.Y := by
            by_contra hc'; exact h1 (hgL0 n l (not_lt.1 hc'))
          linarith
        have h1 := hceL L hL_eL _ _ n _ _ (blkF 𝒟 L Ψ) A (fM * q) (ana Em 𝒟 hm hb₁ hn v) hn hB (hstL_pt n hn)
        rw [heg0, blkOp_zero hB, sub_zero] at h1
        have h2 : CeL * A * (fM * q) * L ^ (-(N : ℝ)) ≤ |CeL| * fM * A * q * L ^ (-(N : ℝ)) := by
          calc CeL * A * (fM * q) * L ^ (-(N : ℝ)) ≤ |CeL| * A * (fM * q) * L ^ (-(N : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (by positivity)) hpow0
            _ = _ := by ring
        exact (mul_le_mul_of_nonneg_left (h1.trans h2) (Real.sqrt_nonneg 2)).trans (le_of_eq (by ring))
      · rw [norm_zero]; positivity
    have bR : ‖termR n‖ ≤ Real.sqrt 2 * |CeR| * fM * A * q * L ^ (-(N : ℝ)) := by
      dsimp [termR]
      split_ifs with hn'
      · refine (hsynD' hn' _).trans ?_
        have hB' := hKb' L A 𝒯₁ I J 𝒩₁ ℳ₂ Ψ n hL1 hn' hΨ'
        have heg0 : (fun (x : NIx 𝒯₁ 𝒩₁ n) (y : NIx 𝒯₁ ℳ₂ n) l => gR n l * blkF 𝒟' L Ψ x y l) = fun _ _ _ => 0 := by
          funext x y l
          by_contra hne
          have h1 := left_ne_zero_of_mul hne
          have h2 := right_ne_zero_of_mul hne
          have hr := (hB'.supp x y l h2).1
          have hsum1 : 5 / 6 * ((n : ℝ) * T.m) ≤ ∑ i : Fin n, (l i).1 := by
            have : ∑ _i : Fin n, (5 / 6 * T.m) ≤ ∑ i : Fin n, (l i).1 :=
              Finset.sum_le_sum fun i _ => by have := (hr.1 i).1; rw [hm'] at this; linarith
            exact (le_of_eq (by simp; ring)).trans this
          have hsum2 : ∑ i : Fin n, (l i).1 < 29 / 25 * P₀.Y := by
            by_contra hc'; exact h1 (hgR0 n l (not_lt.1 hc'))
          linarith
        have h1 := hceR L hL_eR _ _ n _ _ (blkF 𝒟' L Ψ) A (fM * q) (ana Em 𝒟' hm' hb₁' hn' v) hn' hB' (hstR_pt n hn')
        rw [heg0, blkOp_zero hB', sub_zero] at h1
        have h2 : CeR * A * (fM * q) * L ^ (-(N : ℝ)) ≤ |CeR| * fM * A * q * L ^ (-(N : ℝ)) := by
          calc CeR * A * (fM * q) * L ^ (-(N : ℝ)) ≤ |CeR| * A * (fM * q) * L ^ (-(N : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (by positivity)) hpow0
            _ = _ := by ring
        exact (mul_le_mul_of_nonneg_left (h1.trans h2) (Real.sqrt_nonneg 2)).trans (le_of_eq (by ring))
      · rw [norm_zero]; positivity
    refine ((norm_sub_le _ _).trans (add_le_add bL bR)).trans ?_
    have : 0 ≤ (|Csyn| * fM + Real.sqrt 2 * ((|Cc₁| + |Cc₂| + |Cc₃|) * fM) + Real.sqrt 2 * (|Cn'| * (2 * fM))) * A * q * L ^ (-(N : ℝ)) := by positivity
    rw [hC_one]; linarith

end synDiff

end Steps
end IsingCompleteness
