-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalTotal

/-!
# The kinetic energy of the factors relative to each other

`kinF κ = ∑_j E_j |v_j - v̄|²`. It vanishes only if all velocities agree, and then the total mass is the sum of the masses. So a function of the total mass that vanishes near the sums of the masses from
a finite set is bounded by a multiple of `kinF`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

/-- The open forward cone. -/
def cone : Set Vec3 := {κ | 0 < κ.2.2 ∧ κ.1 ^ 2 + κ.2.1 ^ 2 < κ.2.2 ^ 2}

theorem cone_open : IsOpen cone := by
  have h1 : IsOpen {κ : Vec3 | 0 < κ.2.2} := isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {κ : Vec3 | κ.1 ^ 2 + κ.2.1 ^ 2 < κ.2.2 ^ 2} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem cone_add {a b : Vec3} (ha : a ∈ cone) (hb : b ∈ cone) : a + b ∈ cone := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  refine ⟨add_pos a1 b1, ?_⟩
  have h1 : (a.1 * b.1 + a.2.1 * b.2.1) ^ 2 ≤ (a.1 ^ 2 + a.2.1 ^ 2) * (b.1 ^ 2 + b.2.1 ^ 2) := by nlinarith [sq_nonneg (a.1 * b.2.1 - a.2.1 * b.1)]
  have h2 : (a.1 ^ 2 + a.2.1 ^ 2) * (b.1 ^ 2 + b.2.1 ^ 2) ≤ a.2.2 ^ 2 * b.2.2 ^ 2 := mul_le_mul a2.le b2.le (by positivity) (by positivity)
  have h3 : a.1 * b.1 + a.2.1 * b.2.1 ≤ a.2.2 * b.2.2 := (le_abs_self _).trans (abs_le_of_sq_le_sq (by nlinarith) (by positivity))
  change (a.1 + b.1) ^ 2 + (a.2.1 + b.2.1) ^ 2 < (a.2.2 + b.2.2) ^ 2
  nlinarith

theorem goodSet_cone {m Y : ℝ} (hm : 0 < m) : goodSet m Y ⊆ cone := by
  rintro κ ⟨h1, h2, -, -⟩
  have h3 : 0 < κ.2.2 ^ 2 - (κ.1 ^ 2 + κ.2.1 ^ 2) := by
    by_contra h
    have : mass κ = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.1 h)
    linarith
  exact ⟨lt_of_le_of_ne h2 fun h => by rw [← h] at h3; nlinarith [sq_nonneg κ.1, sq_nonneg κ.2.1], by linarith⟩

theorem mass_smooth {κ : Vec3} (h : κ ∈ cone) : ContDiffAt ℝ (⊤ : ℕ∞) mass κ := by
  unfold mass
  refine ContDiffAt.sqrt (by fun_prop) ?_
  have := h.2
  exact (by linarith : 0 < κ.2.2 ^ 2 - (κ.1 ^ 2 + κ.2.1 ^ 2)).ne'

section
variable {k : ℕ}

/-- The kinetic energy of `k` clusters relative to each other. -/
noncomputable def kinF (κ : Fin k → Vec3) : ℝ :=
  ∑ j, (κ j).2.2 * (((κ j).1 / (κ j).2.2 - (∑ i, κ i).1 / (∑ i, κ i).2.2) ^ 2 + ((κ j).2.1 / (κ j).2.2 - (∑ i, κ i).2.1 / (∑ i, κ i).2.2) ^ 2)

/-- All clusters are in the open forward cone. -/
def cones (k : ℕ) : Set (Fin k → Vec3) := {κ | ∀ j, κ j ∈ cone}

theorem cones_open : IsOpen (cones k) := by
  have : cones k = Set.univ.pi fun _ => cone := by ext κ; simp [cones]
  rw [this]; exact isOpen_set_pi Set.finite_univ fun _ _ => cone_open

theorem sum_cone (hk : 1 ≤ k) {κ : Fin k → Vec3} (h : κ ∈ cones k) : ∑ j, κ j ∈ cone := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact Finset.sum_induction_nonempty _ (fun κ => κ ∈ cone) (fun _ _ => cone_add) Finset.univ_nonempty fun j _ => h j

theorem kinF_nonneg {κ : Fin k → Vec3} (h : ∀ j, 0 ≤ (κ j).2.2) : 0 ≤ kinF κ := Finset.sum_nonneg fun j _ => mul_nonneg (h j) (by positivity)

theorem kinF_smooth (hk : 1 ≤ k) : ContDiffOn ℝ (⊤ : ℕ∞) (kinF (k := k)) (cones k) := by
  intro κ hκ
  refine ContDiffAt.contDiffWithinAt ?_
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun κ : Fin k → Vec3 => ∑ i, κ i) κ := by fun_prop
  have hS := sum_cone hk hκ
  have c1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun κ : Fin k → Vec3 => (∑ i, κ i).1) κ := contDiff_fst.contDiffAt.comp κ hs
  have c2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun κ : Fin k → Vec3 => (∑ i, κ i).2.1) κ := (contDiff_fst.comp contDiff_snd).contDiffAt.comp κ hs
  have c3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun κ : Fin k → Vec3 => (∑ i, κ i).2.2) κ := (contDiff_snd.comp contDiff_snd).contDiffAt.comp κ hs
  unfold kinF
  refine ContDiffAt.sum fun j _ => ?_
  have d0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun κ : Fin k → Vec3 => κ j) κ := by fun_prop
  have d1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun κ : Fin k → Vec3 => (κ j).1) κ := contDiff_fst.contDiffAt.comp κ d0
  have d2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun κ : Fin k → Vec3 => (κ j).2.1) κ := (contDiff_fst.comp contDiff_snd).contDiffAt.comp κ d0
  have d3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun κ : Fin k → Vec3 => (κ j).2.2) κ := (contDiff_snd.comp contDiff_snd).contDiffAt.comp κ d0
  have n1 : (κ j).2.2 ≠ 0 := (hκ j).1.ne'
  have n2 : (∑ i, κ i).2.2 ≠ 0 := hS.1.ne'
  exact d3.mul ((((d1.div d3 n1).sub (c1.div c3 n2)).pow 2).add (((d2.div d3 n1).sub (c2.div c3 n2)).pow 2))

/-- If all velocities agree, the total mass is the sum of the masses. -/
theorem mass_sum_of_kinF (hk : 1 ≤ k) {κ : Fin k → Vec3} (h : κ ∈ cones k) (h0 : kinF κ = 0) : mass (∑ j, κ j) = ∑ j, mass (κ j) := by
  set P := ∑ j, κ j with hP
  have hPc : P ∈ cone := sum_cone hk h
  set v1 := P.1 / P.2.2 with hv1
  set v2 := P.2.1 / P.2.2 with hv2
  have hz : ∀ j, (κ j).1 = v1 * (κ j).2.2 ∧ (κ j).2.1 = v2 * (κ j).2.2 := by
    intro j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (h j).1.le (by positivity)).1 h0 j (Finset.mem_univ j)
    have hE := (h j).1
    have h2 := (mul_eq_zero.1 h1).resolve_left hE.ne'
    have h3 : (κ j).1 / (κ j).2.2 - v1 = 0 := by nlinarith [sq_nonneg ((κ j).1 / (κ j).2.2 - v1), sq_nonneg ((κ j).2.1 / (κ j).2.2 - v2)]
    have h4 : (κ j).2.1 / (κ j).2.2 - v2 = 0 := by nlinarith [sq_nonneg ((κ j).1 / (κ j).2.2 - v1), sq_nonneg ((κ j).2.1 / (κ j).2.2 - v2)]
    exact ⟨by rw [← sub_eq_zero.1 h3]; field_simp, by rw [← sub_eq_zero.1 h4]; field_simp⟩
  have key : ∀ (κ : Vec3), 0 ≤ κ.2.2 → κ.1 = v1 * κ.2.2 → κ.2.1 = v2 * κ.2.2 → mass κ = κ.2.2 * Real.sqrt (1 - (v1 ^ 2 + v2 ^ 2)) := by
    intro κ hE h1 h2
    have : κ.2.2 ^ 2 - (κ.1 ^ 2 + κ.2.1 ^ 2) = κ.2.2 ^ 2 * (1 - (v1 ^ 2 + v2 ^ 2)) := by rw [h1, h2]; ring
    rw [mass, this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hE]
  have hP1 : P.1 = v1 * P.2.2 := by rw [hv1]; field_simp [hPc.1.ne']
  have hP2 : P.2.1 = v2 * P.2.2 := by rw [hv2]; field_simp [hPc.1.ne']
  rw [key P hPc.1.le hP1 hP2, Finset.sum_congr rfl fun j _ => key (κ j) (h j).1.le (hz j).1 (hz j).2, ← Finset.sum_mul]
  congr 1
  rw [hP, Prod.snd_sum, Prod.snd_sum]

/-- The energies and momenta of `k` clusters with energies at most `Y`. -/
def goods (k : ℕ) (m Y : ℝ) : Set (Fin k → Vec3) := {κ | ∀ j, κ j ∈ goodSet m Y}

theorem goods_compact (m Y : ℝ) : IsCompact (goods k m Y) := by
  have : goods k m Y = Set.univ.pi fun _ => goodSet m Y := by ext κ; simp [goods]
  rw [this]; exact isCompact_univ_pi fun _ => goodSet_compact m Y

theorem goods_cones {m Y : ℝ} (hm : 0 < m) : goods k m Y ⊆ cones k := fun _ h j => goodSet_cone hm (h j)

/-- **The constant.** If the masses are in `D` and all sums of `k` numbers of `D` are in the open set `V`, `kinF` is bounded below where the total mass is not in `V`. -/
theorem kinF_bound (hk : 1 ≤ k) {m Y : ℝ} (hm : 0 < m) (D : Finset ℝ) {V : Set ℝ} (hV : IsOpen V) (hD : ∀ c : Fin k → ℝ, (∀ j, c j ∈ D) → ∑ j, c j ∈ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ ∈ goods k m Y, (∀ j, mass (κ j) ∈ D) → mass (∑ j, κ j) ∉ V → 1 ≤ C * kinF κ := by
  let Q : Set (Fin k → Vec3) := goods k m Y ∩ ({κ | ∀ j, mass (κ j) ∈ (D : Set ℝ)} ∩ {κ | mass (∑ j, κ j) ∈ Vᶜ})
  have hc1 : IsClosed {κ : Fin k → Vec3 | ∀ j, mass (κ j) ∈ (D : Set ℝ)} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => (D.finite_toSet.isClosed).preimage (HR.continuous_mass.comp (continuous_apply j))
  have hc2 : IsClosed {κ : Fin k → Vec3 | mass (∑ j, κ j) ∈ Vᶜ} := hV.isClosed_compl.preimage (HR.continuous_mass.comp (continuous_finset_sum _ fun j _ => continuous_apply j))
  have hQ : IsCompact Q := (goods_compact m Y).inter_right (hc1.inter hc2)
  rcases Q.eq_empty_or_nonempty with h0 | hne
  · exact ⟨0, le_rfl, fun κ h1 h2 h3 => (Set.eq_empty_iff_forall_notMem.1 h0 κ ⟨h1, h2, h3⟩).elim⟩
  obtain ⟨κ₀, hκ₀, hmin⟩ := hQ.exists_isMinOn hne ((kinF_smooth hk).continuousOn.mono fun κ h => goods_cones hm h.1)
  have hκc : κ₀ ∈ cones k := goods_cones hm hκ₀.1
  have hpos : 0 < kinF κ₀ := lt_of_le_of_ne (kinF_nonneg fun j => (hκc j).1.le) fun h => hκ₀.2.2 (by
    rw [mass_sum_of_kinF hk hκc h.symm]; exact hD _ fun j => Finset.mem_coe.1 (hκ₀.2.1 j))
  refine ⟨(kinF κ₀)⁻¹, by positivity, fun κ h1 h2 h3 => ?_⟩
  have h4 : kinF κ₀ ≤ kinF κ := hmin (⟨h1, h2, h3⟩ : κ ∈ Q)
  rw [inv_mul_eq_div, le_div_iff₀ hpos, one_mul]; exact h4

/-- Smooth cutoffs: one on a compact set, with compact support in an open set. -/
theorem exists_bump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ b : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧ ∀ x ∈ K, b x = 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨b, hb, -, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (Metric.isOpen_thickening (δ := δ) (E := K)) hK.isClosed (Metric.self_subset_thickening hδ K)
  have hts : tsupport b ⊆ Metric.cthickening δ K := by
    rw [tsupport, hs]
    exact Metric.closure_thickening_subset_cthickening δ K
  exact ⟨b, hb, IsCompact.of_isClosed_subset hK.cthickening (isClosed_tsupport b) hts, hts.trans hδU, fun x hx => (h1 x).1 hx⟩

/-- A function that is smooth near a compact set agrees there with the transform of a Schwartz function. -/
theorem exists_hat_on {K U : Set (Fin k → Vec3)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f : (Fin k → Vec3) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∃ h : 𝓢(Fin k → Vec3, ℂ), ∀ κ ∈ K, hat h κ = (f κ : ℂ) := by
  obtain ⟨b, hb, hbc, hbU, hb1⟩ := exists_bump hK hU hKU
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun κ => b κ * f κ := by
    refine contDiff_iff_contDiffAt.2 fun κ => ?_
    by_cases hκ : κ ∈ U
    · exact hb.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hκ))
    · have h0 : (fun κ => b κ * f κ) =ᶠ[nhds κ] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds fun h => hκ (hbU h)] with κ' h
        rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  obtain ⟨h, hh⟩ := exists_hat (fun κ => ((b κ * f κ : ℝ) : ℂ)) (Complex.ofRealCLM.contDiff.comp hs) (hbc.mul_right.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp))
  exact ⟨h, fun κ hκ => by rw [hh, hb1 κ hκ, one_mul]⟩

/-- Every function on the space with one point is smooth. -/
theorem smooth_zero (f : (Fin 0 → Vec3) → ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) f Set.univ := by
  have h : f = fun _ => f 0 := funext fun x => by rw [Subsingleton.elim x 0]
  rw [h]; exact contDiffOn_const

/-- The function `g` of the total mass. -/
theorem exists_hat_mass {m Y : ℝ} (hm : 0 < m) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ∃ h : 𝓢(Fin k → Vec3, ℂ), ∀ κ ∈ goods k m Y, hat h κ = (g (mass (∑ j, κ j)) : ℂ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact exists_hat_on (goods_compact m Y) isOpen_univ (Set.subset_univ _) (smooth_zero _)
  · refine exists_hat_on (goods_compact m Y) cones_open (goods_cones hm) fun κ hκ => ContDiffAt.contDiffWithinAt ?_
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun κ : Fin k → Vec3 => ∑ i, κ i) κ := by fun_prop
    exact hg.contDiffAt.comp κ ((mass_smooth (sum_cone hk hκ)).comp κ hs)

/-- The kinetic energy. -/
theorem exists_hat_kin {m Y : ℝ} (hm : 0 < m) : ∃ h : 𝓢(Fin k → Vec3, ℂ), ∀ κ ∈ goods k m Y, hat h κ = (kinF κ : ℂ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact exists_hat_on (goods_compact m Y) isOpen_univ (Set.subset_univ _) (smooth_zero _)
  · exact exists_hat_on (goods_compact m Y) cones_open (goods_cones hm) (kinF_smooth hk)

end

end IsingCompleteness.Fin6
