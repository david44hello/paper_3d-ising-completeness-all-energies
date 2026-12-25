-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Local
public import IsingCompleteness.Proofs.Readings.Kernel

/-!
# Inputs for large cubes: moments, the residual, and the likelihood ratios
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory Filter

/-! ### Moments -/

/-- **Moments.** The moments of the scalar product of two copies grow slowly, uniformly in the scale and in the volume. -/
theorem moments_le (S : ScalingSequence) {μc : Measure Spins} (hc : IsBulkLaw S.βc μc) {pm pp : ℝ} (h : CriticalScales μc pm pp)
    (hm : MassiveScales S μc) (hK : MomentKernels μc pp) (a : ℕ) (t : ℝ) (ht : 0 ≤ t) : ∃ Am : ℝ, ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∀ (Λ : Finset Site) (n : ℕ) (_ : Λ = cube n) (hΛ : cube (a * S.R k) ⊆ Λ) (r : ℕ) (v w : Site → Fin r → ℝ), (∀ i c, 0 ≤ v i c) →
      (∀ i c, 0 ≤ w i c) → (∀ i, cvol v w i ≤ ((S.R k : ℝ) ^ 3)⁻¹) → ∀ A : ℝ, A ^ 2 = t * (S.R k : ℝ) ^ 6 / S.fieldScale k ^ 2 →
      ∀ j : ℕ, 1 ≤ j → mean2 (boxWeight (S.β k) Λ 0) (fun σ τ =>
        dot2 (sig (loc hΛ : Fin (cnt a (S.R k) r) → Λ) (amp v w A)) σ τ ^ (2 * j)) ≤ (Am * ((2 * j : ℕ) : ℝ)) ^ j := by
  have hR := R_tendsto S hc h hm 1
  obtain ⟨C, hC⟩ := hK a
  obtain ⟨-, -, hpp, -⟩ := h
  obtain ⟨⟨c, C', k₀, hc0, hk⟩, -⟩ := hm
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hR
  refine ⟨(t / c ^ 2 * C ^ 2) ^ 2, max k₀ k₁, fun k hk' Λ n hn hΛ r v w hv hw hsum A hA j hj => ?_⟩
  subst hn
  have hR1 := hk₁ k ((le_max_right _ _).trans hk')
  obtain ⟨-, -, hs1, hs2⟩ := hk k ((le_max_left _ _).trans hk')
  have hS := fieldScale_pos S hR1
  set R := S.R k with hRd
  have hR0 : (0 : ℝ) < R := by positivity
  set sR := scaleS μc R with hsR
  have hsR0 : 0 < sR := by
    have h1 : 0 ≤ sR := Real.sqrt_nonneg _
    rcases h1.eq_or_lt with h2 | h2
    · rw [← h2, mul_zero] at hs2; linarith
    · exact h2
  let E : (Fin (2 * j) → cube (a * R)) → ℝ := fun i => ∫ σ, ∏ l, spin (σ (i l).1) ∂μc
  have hE : ∀ i, |meanW (boxWeight (S.β k) (cube n) 0) fun σ => ∏ l, spin (ext (cube n) σ (i l).1)| ≤ E i := by
    intro i
    have h1 := cube_corr_le (S.β_mem k).1.le (S.β_mem k).2.le hc n Finset.univ fun l => (⟨(i l).1, hΛ (i l).2⟩ : cube n)
    have h2 := griffiths_nonneg (bondJ (S.β k) (cube n)) (bondJ_nonneg (S.β_mem k).1.le _) Finset.univ
      fun l => (⟨(i l).1, hΛ (i l).2⟩ : cube n)
    have e : ∀ (σ : Row (cube n)) (l : Fin (2 * j)), ext (cube n) σ (i l).1 = σ ⟨(i l).1, hΛ (i l).2⟩ := fun σ l =>
      ext_of_mem σ (hΛ (i l).2)
    simp only [e]
    rw [abs_of_nonneg (by exact h2)]
    exact h1
  refine (moment_data A hΛ hv hw hsum (2 * j) E hE).trans ?_
  have hMK := hC R (2 * j) hR1 (by omega) (even_two_mul j)
  have e1 : (((R : ℝ) ^ 3)⁻¹ ^ (2 * j) * ∑ i : Fin (2 * j) → cube (a * R), (((R : ℝ) ^ 3 / sR) ^ (2 * j) * E i) ^ 2) =
      ((R : ℝ) ^ 3 / sR ^ 2) ^ (2 * j) * ∑ i, E i ^ 2 := by
    simp only [mul_pow]
    rw [← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [← pow_mul, mul_comm (2 * j) 2, pow_mul ((R : ℝ) ^ 3 / sR) 2, ← mul_pow]
    congr 1
    field_simp
  change (((R : ℝ) ^ 3)⁻¹ ^ (2 * j) * ∑ i : Fin (2 * j) → cube (a * R), (((R : ℝ) ^ 3 / sR) ^ (2 * j) * E i) ^ 2) ≤ _ at hMK
  rw [e1] at hMK
  have hE0 : 0 ≤ ∑ i, E i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 : A ^ 2 * ((R : ℝ) ^ 3)⁻¹ ≤ t / c ^ 2 * ((R : ℝ) ^ 3 / sR ^ 2) := by
    rw [hA]
    have h4 : (c * sR) ^ 2 ≤ S.fieldScale k ^ 2 := pow_le_pow_left₀ (by positivity) hs1 2
    have e2 : t * (R : ℝ) ^ 6 / S.fieldScale k ^ 2 * ((R : ℝ) ^ 3)⁻¹ = t * (R : ℝ) ^ 3 / S.fieldScale k ^ 2 := by field_simp
    have e3 : t / c ^ 2 * ((R : ℝ) ^ 3 / sR ^ 2) = t * (R : ℝ) ^ 3 / (c * sR) ^ 2 := by field_simp
    rw [e2, e3]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h4
  have h5 : (A ^ 2 * ((R : ℝ) ^ 3)⁻¹) ^ (2 * j) ≤ (t / c ^ 2 * ((R : ℝ) ^ 3 / sR ^ 2)) ^ (2 * j) :=
    pow_le_pow_left₀ (by positivity) h3 _
  refine (mul_le_mul_of_nonneg_right h5 hE0).trans ?_
  rw [mul_pow, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hMK (by positivity)).trans ?_
  set x : ℝ := ((2 * j : ℕ) : ℝ) with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast (by omega : 1 ≤ 2 * j)
  have h6 : (x ^ (pp / 6)) ^ 4 ≤ x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    refine (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith : pp / 6 * ((4 : ℕ) : ℝ) ≤ 1)).trans_eq ?_
    exact Real.rpow_one x
  calc (t / c ^ 2) ^ (2 * j) * (C * x ^ (pp / 6)) ^ (2 * (2 * j))
      = ((t / c ^ 2 * C ^ 2) ^ 2 * (x ^ (pp / 6)) ^ 4) ^ j := by
        rw [pow_mul (t / c ^ 2) 2 j, show 2 * (2 * j) = 4 * j by ring, pow_mul _ 4 j, ← mul_pow]
        congr 1
        ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h6 (by positivity)) j

/-! ### The residual in large cubes -/

theorem resid_eventually (S : ScalingSequence) (k : ℕ) (a r : ℕ) (v w : Site → Fin r → ℝ) (hv : ∀ i c, 0 ≤ v i c)
    (hw : ∀ i c, 0 ≤ w i c) (hV : ∀ c, 0 < tot a (S.R k) v c) (hsum : ∀ i, cvol v w i ≤ ((S.R k : ℝ) ^ 3)⁻¹) (t A : ℝ)
    (hA : A ^ 2 = t * (S.R k : ℝ) ^ 6 / S.fieldScale k ^ 2) (η : ℝ)
    (hη : t ^ 2 * ∑ y ∈ cube (a * S.R k), ((S.R k : ℝ) ^ 3)⁻¹ * (∑ i ∈ cube (a * S.R k), ∑ c, (v i c + w i c) * kap S k y i ^ 2 -
        ∑ c, (∑ i ∈ cube (a * S.R k), v i c * kap S k y i) ^ 2 / tot a (S.R k) v c) < η) :
    ∀ᶠ n in atTop, ∀ hΛ : cube (a * S.R k) ⊆ cube n, mean2 (boxWeight (S.β k) (cube n) 0) (fun σ τ =>
      (dot2 (sig (loc hΛ : Fin (cnt a (S.R k) r) → cube n) (amp v w A)) σ τ -
        dot2 (fun σ => (proj a (S.R k) v).mulVec (sig (loc hΛ) (amp v w A) σ)) σ τ) ^ 2) ≤ η := by
  let T : (Site → Site → ℝ) → ℝ := fun G => ∑ y ∈ cube (a * S.R k), ((S.R k : ℝ) ^ 3)⁻¹ * (∑ i ∈ cube (a * S.R k),
    ∑ c, (v i c + w i c) * G y i ^ 2 - ∑ c, (∑ i ∈ cube (a * S.R k), v i c * G y i) ^ 2 / tot a (S.R k) v c)
  let Gn : ℕ → Site → Site → ℝ := fun n y i => A ^ 2 * cubeMean (S.β k) n fun σ => spin (σ y) * spin (σ i)
  let G : Site → Site → ℝ := fun y i => t * kap S k y i
  have hG : ∀ y i, Tendsto (fun n => Gn n y i) atTop (nhds (G y i)) := by
    intro y i
    have h1 := (bulk_tendsto (S.bulk k) {y, i} (fun σ => spin (σ y) * spin (σ i)) fun σ τ h => by
      rw [h y (by simp), h i (by simp)]).const_mul (A ^ 2)
    have e : A ^ 2 * ∫ σ, spin (σ y) * spin (σ i) ∂(S.μ k) = G y i := by
      simp only [G, kap, corr₂, hA]; ring
    rwa [e] at h1
  have hT : Tendsto (fun n => T (Gn n)) atTop (nhds (T G)) := by
    refine tendsto_finset_sum _ fun y _ => Tendsto.const_mul _ (Tendsto.sub ?_ ?_)
    · exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun c _ => ((hG y i).pow 2).const_mul _
    · exact tendsto_finset_sum _ fun c _ => ((tendsto_finset_sum _ fun i _ => (hG y i).const_mul _).pow 2).div_const _
  have hTG : T G < η := by
    refine lt_of_eq_of_lt ?_ hη
    simp only [T, G]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e1 : ∑ i ∈ cube (a * S.R k), ∑ c, (v i c + w i c) * (t * kap S k y i) ^ 2 =
        t ^ 2 * ∑ i ∈ cube (a * S.R k), ∑ c, (v i c + w i c) * kap S k y i ^ 2 := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∀ c, (∑ i ∈ cube (a * S.R k), v i c * (t * kap S k y i)) ^ 2 / tot a (S.R k) v c =
        t ^ 2 * ((∑ i ∈ cube (a * S.R k), v i c * kap S k y i) ^ 2 / tot a (S.R k) v c) := by
      intro c
      have : ∑ i ∈ cube (a * S.R k), v i c * (t * kap S k y i) = t * ∑ i ∈ cube (a * S.R k), v i c * kap S k y i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
    simp only [e2]
    rw [e1, ← Finset.mul_sum]
    ring
  filter_upwards [hT.eventually (gt_mem_nhds hTG)] with n hn hΛ
  exact (resid_data A hΛ (fun σ => (ising_pos _ _ σ).le) hv hw hV hsum (Gn n) fun y _ i _ => rfl).trans hn.le

/-! ### Likelihood ratios in large cubes -/

theorem lik_eq_cubeProb (β : ℝ) (n : ℕ) (I A : Finset Site) (η : Spins) (a σ : Row (cube n))
    (ha : ∀ x : cube n, x.1 ∈ A → a x = η x.1) (hσ : ∀ x : cube n, x.1 ∈ I → σ x = η x.1) :
    lik (inside (cube n) I) (inside (cube n) A) (boxWeight β (cube n) 0) a σ =
      PinsAux.cubeProb β n (I ∪ A) η / (PinsAux.cubeProb β n I η * PinsAux.cubeProb β n A η) := by
  have hp : ∀ σ, 0 < boxWeight β (cube n) 0 σ := fun σ => ising_pos _ _ σ
  have hmarg : ∀ (B : Finset Site) (b : Row (cube n)), (∀ x : cube n, x.1 ∈ B → b x = η x.1) →
      ∑ ρ, pinW (inside (cube n) B) b (boxWeight β (cube n) 0) ρ = margW (cubeWeight β n) (PinsAux.cubeSet n B) fun x => η x.1 := by
    intro B b hb
    unfold margW
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hiff : AgreeOn (inside (cube n) B) b ρ ↔ AgreeOn (PinsAux.cubeSet n B) (fun x : cube n => η x.1) ρ := by
      constructor
      · intro h x hx
        have hx' := PinsAux.mem_cubeSet.1 hx
        exact (hb x hx').symm.trans (h x (mem_inside.2 hx'))
      · intro h x hx
        have hx' := mem_inside.1 hx
        exact (hb x hx').trans (h x (PinsAux.mem_cubeSet.2 hx'))
    by_cases h : AgreeOn (inside (cube n) B) b ρ
    · rw [pinW_of_agree _ h, ite_eq_left (hiff.1 h), cubeWeight_eq_box]
    · rw [pinW_of_not _ h, ite_eq_right fun h' => h (hiff.2 h')]
  have hjoint : ∑ ρ, pinW (inside (cube n) A) a (pinW (inside (cube n) I) σ (boxWeight β (cube n) 0)) ρ =
      margW (cubeWeight β n) (PinsAux.cubeSet n (I ∪ A)) fun x => η x.1 := by
    have e1 : pinW (inside (cube n) A) a (pinW (inside (cube n) I) σ (boxWeight β (cube n) 0)) =
        pinW (inside (cube n) A) (fun x => η x.1) (pinW (inside (cube n) I) (fun x => η x.1) (boxWeight β (cube n) 0)) := by
      rw [pinW_congr _ (fun x hx => ha x (mem_inside.1 hx) : AgreeOn (inside (cube n) A) a fun x => η x.1),
        pinW_congr _ (fun x hx => hσ x (mem_inside.1 hx) : AgreeOn (inside (cube n) I) σ fun x => η x.1)]
    rw [e1, pinW_union]
    have e2 : inside (cube n) A ∪ inside (cube n) I = inside (cube n) (I ∪ A) := by
      ext x; simp only [Finset.mem_union, mem_inside]; tauto
    rw [e2]
    exact hmarg (I ∪ A) (fun x => η x.1) fun x _ => rfl
  unfold lik cmean PinsAux.cubeProb
  rw [meanW_pat, meanW_pat, hjoint, hmarg I σ hσ, hmarg A a ha]
  simp only [cubeWeight_eq_box]
  have hz : (∑ ρ, boxWeight β (cube n) 0 ρ) ≠ 0 := (isingSum_pos _ _).ne'
  field_simp

theorem lik_eventually {β : ℝ} {μ : Measure Spins} (hμ : IsBulkLaw β μ) (I A : Finset Site) (hdis : Disjoint I A) (K : ℝ)
    (h : ∀ η : Spins, |Real.log (cylProb μ (I ∪ A) η / (cylProb μ I η * cylProb μ A η))| ≤ K) :
    ∀ᶠ n in atTop, ∀ a σ : Row (cube n),
      Real.exp (-(K + 1)) ≤ lik (inside (cube n) I) (inside (cube n) A) (boxWeight β (cube n) 0) a σ ∧
        lik (inside (cube n) I) (inside (cube n) A) (boxWeight β (cube n) 0) a σ ≤ Real.exp (K + 1) := by
  classical
  let ratio : ℕ → Spins → ℝ := fun n η =>
    PinsAux.cubeProb β n (I ∪ A) η / (PinsAux.cubeProb β n I η * PinsAux.cubeProb β n A η)
  have h1 : ∀ u : Row (I ∪ A : Finset Site), ∀ᶠ n in atTop,
      Real.exp (-(K + 1)) ≤ ratio n (ext _ u) ∧ ratio n (ext _ u) ≤ Real.exp (K + 1) := by
    intro u
    have p1 := cylProb_pos β μ hμ (I ∪ A) (ext _ u)
    have p2 := cylProb_pos β μ hμ I (ext _ u)
    have p3 := cylProb_pos β μ hμ A (ext _ u)
    have h2 : Tendsto (fun n => ratio n (ext _ u)) atTop (nhds (cylProb μ (I ∪ A) (ext _ u) /
        (cylProb μ I (ext _ u) * cylProb μ A (ext _ u)))) :=
      (PinsAux.cubeProb_tendsto hμ _ _).div ((PinsAux.cubeProb_tendsto hμ _ _).mul (PinsAux.cubeProb_tendsto hμ _ _))
        (mul_pos p2 p3).ne'
    have p4 := div_pos p1 (mul_pos p2 p3)
    have h3 := abs_le.1 (h (ext _ u))
    have h4 : Real.exp (-(K + 1)) < cylProb μ (I ∪ A) (ext _ u) / (cylProb μ I (ext _ u) * cylProb μ A (ext _ u)) := by
      rw [← Real.lt_log_iff_exp_lt p4]; linarith [h3.1]
    have h5 : cylProb μ (I ∪ A) (ext _ u) / (cylProb μ I (ext _ u) * cylProb μ A (ext _ u)) < Real.exp (K + 1) := by
      rw [← Real.log_lt_iff_lt_exp p4]; linarith [h3.2]
    filter_upwards [h2.eventually (lt_mem_nhds h4), h2.eventually (gt_mem_nhds h5)] with n h6 h7
    exact ⟨h6.le, h7.le⟩
  filter_upwards [eventually_all.2 h1, PinsAux.eventually_subset_cube (I ∪ A)] with n hn hsub a σ
  let u : Row (I ∪ A : Finset Site) := fun x => if x.1 ∈ A then a ⟨x.1, hsub x.2⟩ else σ ⟨x.1, hsub x.2⟩
  have := hn u
  rw [lik_eq_cubeProb β n I A (ext _ u) a σ (fun x hx => ?_) fun x hx => ?_]
  · exact this
  · rw [ext_of_mem u (Finset.mem_union_right I hx)]
    exact (ite_eq_left hx).symm
  · rw [ext_of_mem u (Finset.mem_union_left A hx)]
    exact (ite_eq_right (Finset.disjoint_left.1 hdis hx)).symm

/-! ### A limit of quotients -/

theorem tendsto_frac {x y z : ℕ → ℝ} {X Y Z : ℝ} (hx : Tendsto x atTop (nhds X)) (hy : Tendsto y atTop (nhds Y))
    (hz : Tendsto z atTop (nhds Z)) (h1 : ∀ n, 0 ≤ x n ∧ x n ≤ z n) (h2 : ∀ n, 0 ≤ y n ∧ y n ≤ z n) :
    Tendsto (fun n => x n * y n / z n) atTop (nhds (X * Y / Z)) := by
  by_cases hZ : Z = 0
  · have hX : X = 0 := by
      refine le_antisymm ?_ (ge_of_tendsto' hx fun n => (h1 n).1)
      rw [← hZ]
      exact le_of_tendsto_of_tendsto' hx hz fun n => (h1 n).2
    rw [hZ, div_zero]
    rw [hX] at hx
    refine squeeze_zero (fun n => div_nonneg (mul_nonneg (h1 n).1 (h2 n).1) ((h1 n).1.trans (h1 n).2)) (fun n => ?_) hx
    exact div_le_of_le_mul₀ ((h1 n).1.trans (h1 n).2) (h1 n).1 (mul_le_mul_of_nonneg_left (h2 n).2 (h1 n).1)
  · exact (hx.mul hy).div hz hZ

end ReadingsAux
end IsingCompleteness
