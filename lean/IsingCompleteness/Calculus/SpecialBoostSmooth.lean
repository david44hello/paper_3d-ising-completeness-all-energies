-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostDiff
public import IsingCompleteness.Calculus.StepsParts

/-!
# First differences on localized vectors of bounded energy

An occupied vector `u` with energies at most `Y` that lives in balls of radius `r` is `e^{-H} g` with a localized vector `g`, up to a small error. So a boost of rapidity `h` about the centres of the balls changes it by at most `C r h ‖u‖`, and a translation by `t`
by at most `C t ‖u‖`.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The part of a vector outside of a region. -/
noncomputable def tlB {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x : T.HH ι) : ℝ := ‖Em.emb ι x - S.KE ω B (Em.emb ι x)‖

/-- **Localized vectors of bounded energy are smooth.** -/
theorem smooth_form (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) : ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p : ℕ) (s : ℝ) (A : Set (ι × Plane)) (u : T.HH ι),
    d₀ ≤ s → Covered p A → T.Occupied u → EnergiesIn (T.stepH ι) (Set.Iic Y) u → ∃ g : S.KK ω ι, S.KE ω (nbhd s A) g = g ∧ ‖g‖ ≤ C * ‖u‖ ∧
      ‖Em.emb ι u - Spc.KS S ω ι g‖ ≤ C * (tlB Em A u + p * Real.exp (-(c * Real.sqrt s)) * ‖u‖) := by
  have hm := T.m_pos
  set d := max Y T.m with hd
  have hd1 : T.m ≤ d := le_max_right _ _
  obtain ⟨Λ, φ, hΛ, hφ, -, hφ1⟩ := exists_gevrey_cutoff (T.m / 4) (T.m / 2) d (d + 1) (by linarith) (by linarith) (by linarith)
  obtain ⟨Λ', hΛ', hG⟩ := Spc.gevrey_exp hΛ (by linarith : (0 : ℝ) ≤ d + 1) hφ
  set G := fun x => φ x * Real.exp x with hGd
  obtain ⟨D, hD0, hD⟩ := Spc.funOf_KS (ω := ω) hIn.lattice hω (Fib.gevrey_ofEnergy hG)
  obtain ⟨C, c, d₀, hC, hc, hloc⟩ := Spc.K_fun_local (ω := ω) hIn.lattice hω (by linarith : 0 < T.m / 4) (by linarith : T.m / 4 < d + 1) hΛ' hG
  refine ⟨C + D + 1, c, d₀, by positivity, hc, fun ι _ _ p s A u hs hA hu hE => ?_⟩
  have e := (Fib.funOf_exp (hD ι).1 (Fib.gevrey_ofEnergy hG) (F := φ) (fun x => mul_comm _ _)).1
  have h1 : funOf φ (T.stepH ι) u = u := Steps.funOf_id (by linarith : 0 < T.m / 4) hφ (fun E h1 h2 => hφ1 E ⟨h1, h2.trans (le_max_left _ _)⟩) hu hE
  set f := Em.emb ι u with hf
  have hfn : ‖f‖ = ‖u‖ := (Em.emb ι).norm_map u
  have h2 : Spc.KS S ω ι (funOf G (Spc.KS S ω ι) f) = f := by
    have h3 : Em.emb ι (funOf φ (T.stepH ι) u) = funOf φ (Spc.KS S ω ι) f := Em.emb_fun ι φ u hφ.1.continuous (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport φ).trans hφ.2.1))
      (hφ.2.1.trans fun x hx => lt_of_lt_of_le (by linarith : 0 < T.m / 4) hx.1)
    rw [h1] at h3
    conv_rhs => rw [hf, h3, ← e]
    rfl
  set g₀ := funOf G (Spc.KS S ω ι) (S.KE ω A f) with hg₀
  have hop : ∀ x, ‖funOf G (Spc.KS S ω ι) x‖ ≤ D * ‖x‖ := fun x => (funOf G (Spc.KS S ω ι)).le_of_opNorm_le (hD ι).2.2.2 x
  have hu0 := norm_nonneg u
  have hp : 0 ≤ (p : ℝ) * Real.exp (-(c * Real.sqrt s)) * ‖u‖ := by positivity
  have ht : 0 ≤ tlB Em A u := norm_nonneg _
  refine ⟨S.KE ω (nbhd s A) g₀, ?_, ?_, ?_⟩
  · exact congrArg (fun B => B g₀) (LimB.KE_comp S (ω := ω) (subset_refl (nbhd s A)))
  · calc _ ≤ ‖g₀‖ := LimB.norm_KE_apply_le S _ _
      _ ≤ D * ‖S.KE ω A f‖ := hop _
      _ ≤ D * ‖u‖ := by rw [← hfn]; exact mul_le_mul_of_nonneg_left (LimB.norm_KE_apply_le S _ _) hD0
      _ ≤ _ := by nlinarith
  · have h4 : f - Spc.KS S ω ι (S.KE ω (nbhd s A) g₀) = Spc.KS S ω ι (funOf G (Spc.KS S ω ι) (f - S.KE ω A f)) + Spc.KS S ω ι (g₀ - S.KE ω (nbhd s A) g₀) := by
      rw [map_sub (funOf G (Spc.KS S ω ι)), map_sub, map_sub, h2]; abel
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    have h5 := (LimB.norm_Kheat_apply_le S (ω := ω) (fun _ : ι => 1) (funOf G (Spc.KS S ω ι) (f - S.KE ω A f))).trans (hop _)
    have h6 := (LimB.norm_Kheat_apply_le S (ω := ω) (fun _ : ι => 1) (g₀ - S.KE ω (nbhd s A) g₀)).trans (hloc ι p s A hs hA f)
    rw [hfn] at h6
    refine (add_le_add h5 h6).trans ?_
    change D * tlB Em A u + _ ≤ _
    nlinarith [mul_nonneg hC.le ht, mul_nonneg hD0 hp]

/-- **Translations** of all factors. -/
theorem trans_first (Y : ℝ) (ι : Type) [Fintype ι] (t : ι → Vec3) (h : ℝ) (ht : ∀ i, ‖t i‖ ≤ h) (u : T.HH ι) (hE : EnergiesIn (T.stepH ι) (Set.Iic Y) u) :
    ‖(HT.map fun i => T.U (t i)) u - u‖ ≤ Fintype.card ι * (12 * h * (Real.exp Y * ‖u‖)) := by
  obtain ⟨g, h1, h2⟩ := Clus.energy_inv (Steps.stepH_isPositive T ι) hE 1
  rw [pow_one] at h1
  have h2' : ‖g‖ ≤ Real.exp Y * ‖u‖ := by simpa using h2
  have h3 := tele (A := fun i => T.U (t i)) (B := fun _ : ι => ContinuousLinearMap.id ℂ T.H) (fun i => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [T.U_norm, one_mul]) (fun _ => ContinuousLinearMap.norm_id_le) u
  have e : (HT.map fun _ : ι => ContinuousLinearMap.id ℂ T.H) u = u := by rw [HT.map_id]; rfl
  rw [e] at h3
  refine h3.trans ((Finset.sum_le_card_nsmul _ _ (12 * h * (Real.exp Y * ‖u‖)) fun i _ => ?_).trans (by rw [Finset.card_univ, nsmul_eq_mul]))
  rw [atf_id]
  have h4 := atf_U_diff i (t i) g
  rw [h1] at h4
  refine h4.trans ?_
  have := norm_nonneg (t i)
  have h5 := ht i
  have h6 : 0 ≤ h := this.trans h5
  gcongr

/-- **Boosts** of all factors about the centres of the balls. -/
theorem boost_first (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) : ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ d₀ ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι] (z : ι → Plane) (r : ℝ) (j : Fin 2) (η : ι → ℝ) (h : ℝ) (u : T.HH ι),
    d₀ ≤ r → T.Occupied u → EnergiesIn (T.stepH ι) (Set.Iic Y) u → (∀ i, |η i| ≤ h) →
      ‖(HT.map fun i => cbst T j (z i) (η i)) u - u‖ ≤ C * Fintype.card ι * (r * h) * ‖u‖ + C * (tlB Em (balls z fun _ => r) u + Fintype.card ι * (1 + r) ^ 2 * Real.exp (-(c * Real.sqrt r)) * ‖u‖) := by
  obtain ⟨C₁, c, d₀, hC₁, hc, h1⟩ := smooth_form Em hIn hω Y
  obtain ⟨C₂, hC₂, h2⟩ := boost_diff Em hIn hω
  refine ⟨2 * C₂ * C₁ + 50 * C₁, c, max d₀ 1, by positivity, hc, le_max_right _ _, fun ι _ _ z r j η h u hr hu hE hη => ?_⟩
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
  have hh : 0 ≤ h := (abs_nonneg _).trans (hη (Classical.arbitrary ι))
  obtain ⟨p, hp, hpc⟩ := LimB.covered_balls z r hr1
  obtain ⟨g, hg, hgn, hgu⟩ := h1 ι p r (balls z fun _ => r) u ((le_max_left _ _).trans hr) hp hu hE
  -- the smooth vector in the limit theory
  have hsub : nbhd r (balls z fun _ => r) ⊆ balls z fun _ => 2 * r := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hx
    have hy' : dist y (z x.1) ≤ r := hy
    have := dist_triangle x.2 y (z x.1)
    change dist x.2 (z x.1) ≤ 2 * r
    linarith
  have hg2 : S.KE ω (balls z fun _ => 2 * r) g = g := by
    conv_lhs => rw [← hg]
    have := congrArg (fun B => B g) (LimB.KE_comp' S (ω := ω) hsub)
    exact this.trans hg
  obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω (ι := ι) 1 one_pos (balls z fun _ => 2 * r) (by
    obtain ⟨p', hp', -⟩ := LimB.covered_balls z (2 * r) (by linarith)
    exact Spc.covered_bounded hp')
  set u₁ := Q g with hu₁
  have hu₁' : Em.emb ι u₁ = Spc.KS S ω ι g := by rw [hu₁, hQ, hg2]; rfl
  have hd : ‖u - u₁‖ ≤ C₁ * (tlB Em (balls z fun _ => r) u + p * Real.exp (-(c * Real.sqrt r)) * ‖u‖) := by
    rw [← (Em.emb ι).norm_map, map_sub, hu₁']; exact hgu
  have hiso : ∀ x : T.HH ι, ‖(HT.map fun i => cbst T j (z i) (η i)) x‖ = ‖x‖ := fun x => HT.norm_map_of_isometry _ (fun i v => cbst_norm j (z i) (η i) v) x
  have h3 := tele (A := fun i => cbst T j (z i) (η i)) (B := fun _ : ι => ContinuousLinearMap.id ℂ T.H) (fun i => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [cbst_norm, one_mul]) (fun _ => ContinuousLinearMap.norm_id_le) u₁
  have e : (HT.map fun _ : ι => ContinuousLinearMap.id ℂ T.H) u₁ = u₁ := by rw [HT.map_id]; rfl
  rw [e] at h3
  have h4 : ‖(HT.map fun i => cbst T j (z i) (η i)) u₁ - u₁‖ ≤ Fintype.card ι * (C₂ * (2 * r) * h * (C₁ * ‖u‖)) := by
    refine h3.trans ((Finset.sum_le_card_nsmul _ _ (C₂ * (2 * r) * h * (C₁ * ‖u‖)) fun i _ => ?_).trans (by rw [Finset.card_univ, nsmul_eq_mul]))
    rw [atf_id]
    refine (h2 ι z (2 * r) j i (η i) g u₁ (by linarith) hg2 hu₁').trans ?_
    have := hη i
    gcongr
  have e2 : (HT.map fun i => cbst T j (z i) (η i)) u - u = ((HT.map fun i => cbst T j (z i) (η i)) u₁ - u₁) + ((HT.map fun i => cbst T j (z i) (η i)) (u - u₁) - (u - u₁)) := by rw [map_sub]; abel
  rw [e2]
  refine (norm_add_le _ _).trans ((add_le_add h4 ((norm_sub_le _ _).trans (le_of_eq (by rw [hiso, ← two_mul])))).trans ?_)
  have hu0 := norm_nonneg u
  have ht : 0 ≤ tlB Em (balls z fun _ => r) u := norm_nonneg _
  have hE0 := (Real.exp_pos (-(c * Real.sqrt r))).le
  have hN : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h5 : (p : ℝ) * Real.exp (-(c * Real.sqrt r)) * ‖u‖ ≤ 25 * (Fintype.card ι * (1 + r) ^ 2 * Real.exp (-(c * Real.sqrt r)) * ‖u‖) := by
    calc _ ≤ 25 * (1 + r) ^ 2 * Fintype.card ι * Real.exp (-(c * Real.sqrt r)) * ‖u‖ := by gcongr
      _ = _ := by ring
  set X := Fintype.card ι * (1 + r) ^ 2 * Real.exp (-(c * Real.sqrt r)) * ‖u‖ with hX
  have hX0 : 0 ≤ X := by positivity
  have hZ : 0 ≤ (Fintype.card ι : ℝ) * (r * h) * ‖u‖ := by positivity
  have h6 : 2 * ‖u - u₁‖ ≤ 2 * (C₁ * (tlB Em (balls z fun _ => r) u + 25 * X)) := by
    refine mul_le_mul_of_nonneg_left (hd.trans ?_) zero_le_two
    exact mul_le_mul_of_nonneg_left (by linarith) hC₁.le
  refine (add_le_add le_rfl h6).trans ?_
  have hCC : 0 ≤ C₂ * C₁ := by positivity
  nlinarith [mul_nonneg hC₁.le ht, mul_nonneg hC₁.le hX0, mul_nonneg hC₁.le hZ, mul_nonneg hCC hX0, mul_nonneg hCC ht]

end

end IsingCompleteness.Bst
