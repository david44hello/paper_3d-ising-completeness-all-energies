-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionRead
public import IsingCompleteness.Calculus.FrameDefs

/-!
# The parts of a vector in the cells of a cutting are almost orthogonal

The statements `synthesis_le` and `parts_le` of `Calculus/Frame.lean`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Numbers -/

theorem exists_v (d : ℝ) (hd : 1 ≤ d) : ∃ v : ℝ, 1 ≤ v ∧ v = d ^ (1 / 10 : ℝ) ∧ d = v ^ 10 := by
  refine ⟨d ^ (1 / 10 : ℝ), Real.one_le_rpow hd (by norm_num), rfl, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  norm_num

/-- Numbers of cells are small compared with the errors of the product maps. -/
theorem cells_small (a C : ℝ) (ha : 0 < a) (hC : 0 < C) (n₀ : ℕ) : ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, Real.exp (-(a / 2 * d)) ≤ 1 / 100 ∧ ∀ R N : ℝ, 0 ≤ R → R ≤ Real.exp (2 * d ^ (1 / 10 : ℝ)) → 0 ≤ N → N ≤ Real.exp (2 * d ^ (1 / 10 : ℝ)) →
    C * (49 * (1 + R) ^ 2 * (n₀ + N + 1)) * (1 + (n₀ + 1) * (N + 1) ^ n₀) ^ 2 * Real.exp (-(a * d)) ≤ Real.exp (-(a / 2 * d)) := by
  obtain ⟨K, hK, h1⟩ := poly_le_exp (C * (49 * 2 ^ 2 * (n₀ + 1 + 1)) * (1 + (n₀ + 1) * (1 + 1) ^ n₀) ^ 2) (by positivity) 0
  refine ⟨max 1 (max (200 / a) ((max 1 (2 * (K + 2 * (3 + 2 * n₀)) / a)) ^ 10)), le_max_left _ _, fun d hd => ?_⟩
  have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
  obtain ⟨v, hv1, hv, hdv⟩ := exists_v d hd1
  have hd2 : 200 ≤ d * a := (div_le_iff₀ ha).1 ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
  have hd3 : (max 1 (2 * (K + 2 * (3 + 2 * n₀)) / a)) ^ 10 ≤ v ^ 10 := by rw [← hdv]; exact (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hv2 : max 1 (2 * (K + 2 * (3 + 2 * n₀)) / a) ≤ v := le_of_pow_le_pow_left₀ (by norm_num) (by linarith) hd3
  have hv3 : 2 * (K + 2 * (3 + 2 * n₀)) ≤ v * a := (div_le_iff₀ ha).1 ((le_max_right _ _).trans hv2)
  constructor
  · rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := Real.add_one_le_exp (a / 2 * d)
    nlinarith
  · intro R N hR0 hR hN0 hN
    rw [← hv] at hR hN
    set E := Real.exp (2 * v) with hE
    have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
    have h2 := h1 v hv1
    rw [pow_zero, mul_one] at h2
    have e1 : (1 + R) ^ 2 ≤ 2 ^ 2 * E ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e2 : (n₀ + N + 1 : ℝ) ≤ (n₀ + 1 + 1) * E := by nlinarith [Nat.cast_nonneg (α := ℝ) n₀]
    have e3 : (N + 1 : ℝ) ≤ (1 + 1) * E := by linarith
    have e4 : (1 + (n₀ + 1) * (N + 1) ^ n₀ : ℝ) ≤ (1 + (n₀ + 1) * (1 + 1) ^ n₀) * E ^ n₀ := by
      have h3 : (N + 1 : ℝ) ^ n₀ ≤ (1 + 1) ^ n₀ * E ^ n₀ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e3 _
      have h4 : (1 : ℝ) ≤ E ^ n₀ := one_le_pow₀ hE1
      calc (1 + (n₀ + 1) * (N + 1) ^ n₀ : ℝ) ≤ E ^ n₀ + (n₀ + 1) * ((1 + 1) ^ n₀ * E ^ n₀) := by gcongr
        _ = _ := by ring
    calc C * (49 * (1 + R) ^ 2 * (n₀ + N + 1)) * (1 + (n₀ + 1) * (N + 1) ^ n₀) ^ 2 * Real.exp (-(a * d))
        ≤ C * (49 * (2 ^ 2 * E ^ 2) * ((n₀ + 1 + 1) * E)) * ((1 + (n₀ + 1) * (1 + 1) ^ n₀) * E ^ n₀) ^ 2 * Real.exp (-(a * d)) := by gcongr
      _ = (C * (49 * 2 ^ 2 * (n₀ + 1 + 1)) * (1 + (n₀ + 1) * (1 + 1) ^ n₀) ^ 2) * E ^ (3 + 2 * n₀) * Real.exp (-(a * d)) := by ring
      _ ≤ Real.exp (K * v) * E ^ (3 + 2 * n₀) * Real.exp (-(a * d)) := by gcongr
      _ = Real.exp ((K + 2 * (3 + 2 * n₀)) * v - a * d) := by
        rw [hE, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        ring
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h5 : (K + 2 * (3 + 2 * n₀)) * v ≤ a / 2 * d := by
          calc (K + 2 * (3 + 2 * n₀)) * v ≤ (v * a / 2) * v := by gcongr; linarith
            _ = a / 2 * v ^ 2 := by ring
            _ ≤ a / 2 * v ^ 10 := by gcongr <;> first | exact hv1 | norm_num
            _ = _ := by rw [← hdv]
        linarith

/-- A sum of vectors that are almost orthogonal, except inside of small groups. -/
theorem schur_sum {X 𝒮 : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Fintype 𝒮] (V : 𝒮 → X) (c x : 𝒮 → ℝ) (hc : ∀ s, 0 ≤ c s) (r : 𝒮 → 𝒮 → Prop) [∀ s t, Decidable (r s t)]
    (hr : ∀ s t, r s t → r t s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : ∀ s t, r s t → ‖⟪V s, V t⟫_ℂ‖ ≤ a * (x s * x t)) (h2 : ∀ s t, ¬ r s t → ‖⟪V s, V t⟫_ℂ‖ ≤ b * (x s * x t))
    (hsum : ∀ s, ∑ t, (if r s t then c t else 0) ≤ 1) : ‖∑ s, (c s : ℂ) • V s‖ ^ 2 ≤ (a + b * ∑ t, c t) * ∑ s, c s * x s ^ 2 := by
  let B : 𝒮 → 𝒮 → ℝ := fun s t => if r s t then a else b
  have hB0 : ∀ s t, 0 ≤ B s t := fun s t => by simp only [B]; split_ifs <;> assumption
  have hBs : ∀ s t, B s t = B t s := fun s t => by
    simp only [B]
    by_cases h : r s t
    · rw [if_pos h, if_pos (hr s t h)]
    · rw [if_neg h, if_neg fun h' => h (hr t s h')]
  have hBi : ∀ s t, ‖⟪V s, V t⟫_ℂ‖ ≤ B s t * (x s * x t) := fun s t => by
    simp only [B]
    by_cases h : r s t
    · rw [if_pos h]; exact h1 s t h
    · rw [if_neg h]; exact h2 s t h
  have e1 : ‖∑ s, (c s : ℂ) • V s‖ ^ 2 ≤ ∑ s, ∑ t, c s * c t * (B s t * (x s * x t)) := by
    have h3 : ((‖∑ s, (c s : ℂ) • V s‖ ^ 2 : ℝ) : ℂ) = ∑ s, ∑ t, ((c s * c t : ℝ) : ℂ) * ⟪V s, V t⟫_ℂ := by
      have h4 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ s, (c s : ℂ) • V s)
      rw [sum_inner] at h4
      push_cast
      refine h4.symm.trans (Finset.sum_congr rfl fun s _ => ?_)
      rw [inner_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      ring
    have h5 := congrArg norm h3
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h5
    rw [h5]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hc s) (hc t))]
    exact mul_le_mul_of_nonneg_left (hBi s t) (mul_nonneg (hc s) (hc t))
  have e2 : ∑ s, ∑ t, c s * c t * (B s t * (x s * x t)) ≤ ∑ s, ∑ t, (c s * c t * B s t * x s ^ 2 / 2 + c s * c t * B s t * x t ^ 2 / 2) := by
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
    have h6 : x s * x t ≤ x s ^ 2 / 2 + x t ^ 2 / 2 := by nlinarith [sq_nonneg (x s - x t)]
    have h7 := mul_le_mul_of_nonneg_left h6 (mul_nonneg (mul_nonneg (hc s) (hc t)) (hB0 s t))
    linarith
  have e3 : ∑ s, ∑ t, (c s * c t * B s t * x s ^ 2 / 2 + c s * c t * B s t * x t ^ 2 / 2) = ∑ s, c s * x s ^ 2 * ∑ t, c t * B s t := by
    have h8 : ∑ s, ∑ t, c s * c t * B s t * x t ^ 2 / 2 = ∑ s, ∑ t, c s * c t * B s t * x s ^ 2 / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [hBs t s]
      ring
    simp only [Finset.sum_add_distrib]
    rw [h8, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have e4 : ∀ s, ∑ t, c t * B s t ≤ a + b * ∑ t, c t := fun s => by
    calc ∑ t, c t * B s t ≤ ∑ t, (a * (if r s t then c t else 0) + b * c t) := by
          refine Finset.sum_le_sum fun t _ => ?_
          simp only [B]
          split_ifs
          · nlinarith [mul_nonneg hb (hc t)]
          · linarith
      _ = a * ∑ t, (if r s t then c t else 0) + b * ∑ t, c t := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (hsum s) ha
        linarith
  calc _ ≤ _ := e1
    _ ≤ _ := e2
    _ = _ := e3
    _ ≤ ∑ s, c s * x s ^ 2 * (a + b * ∑ t, c t) := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (e4 s) (mul_nonneg (hc s) (sq_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-! ### Names -/

section names
variable {𝒯 : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n₀ : ℕ}

/-- All names of parts with at most `n₀` cells. -/
abbrev Nm (𝒯 : Cutting) (ι : Type) (𝒩 : Finset (ι × 𝒯.Z)) (n₀ : ℕ) : Type := Σ n : Fin (n₀ + 1), Names 𝒯 (ι := ι) 𝒩 n

/-- The name as an injective map to the list. -/
def Names.sub {n : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) : Fin n → 𝒩 := fun i => ⟨p.1 i, p.2.2 i⟩

theorem Names.sub_inj {n : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) : Function.Injective (Names.sub p) := fun _ _ h => p.2.1 (congrArg Subtype.val h)

/-- The name in another order. -/
def Names.perm {n : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) (π : Equiv.Perm (Fin n)) : Names 𝒯 (ι := ι) 𝒩 n := ⟨p.1 ∘ π, p.2.1.comp π.injective, fun i => p.2.2 (π i)⟩

/-- The weight `1 / n!`. -/
noncomputable def wgt (s : Nm 𝒯 ι 𝒩 n₀) : ℝ := ((s.1 : ℕ).factorial : ℝ)⁻¹

theorem wgt_nonneg (s : Nm 𝒯 ι 𝒩 n₀) : 0 ≤ wgt s := by unfold wgt; positivity

theorem wgt_le_one (s : Nm 𝒯 ι 𝒩 n₀) : wgt s ≤ 1 := by
  unfold wgt
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))

/-- The names of the same set of cells. -/
def SameCells (s t : Nm 𝒯 ι 𝒩 n₀) : Prop := Set.range s.2.1 = Set.range t.2.1

/-- A name of the same set of cells is the name in another order. -/
theorem sameCells_perm {s t : Nm 𝒯 ι 𝒩 n₀} (h : SameCells s t) : ∃ π : Equiv.Perm (Fin s.1), t = ⟨s.1, Names.perm s.2 π⟩ := by
  obtain ⟨n, p, hp, hpm⟩ := s
  obtain ⟨m, q, hq, hqm⟩ := t
  have h' : Set.range p = Set.range q := h
  have hc : (n : ℕ) = m := by
    have h1 := Set.ncard_range_of_injective hp
    have h2 := Set.ncard_range_of_injective hq
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 h2
    rw [← h1, ← h2, h']
  have hnm : n = m := Fin.ext hc
  subst hnm
  have h3 : ∀ i, ∃ j, p j = q i := fun i => by
    have : q i ∈ Set.range p := by rw [h']; exact ⟨i, rfl⟩
    exact this
  choose π hπ using h3
  have hinj : Function.Injective π := fun i j hij => hq (by rw [← hπ i, ← hπ j, hij])
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), ?_⟩
  congr 1
  exact Subtype.ext (funext fun i => (hπ i).symm)

open Classical in
theorem sum_same_le (s : Nm 𝒯 ι 𝒩 n₀) : ∑ t : Nm 𝒯 ι 𝒩 n₀, (if SameCells s t then wgt t else 0) ≤ 1 := by
  let Φ : Equiv.Perm (Fin s.1) → Nm 𝒯 ι 𝒩 n₀ := fun π => ⟨s.1, Names.perm s.2 π⟩
  rw [← Finset.sum_filter]
  have hsub : (Finset.univ.filter fun t => SameCells s t) ⊆ Finset.univ.image Φ := fun t ht => by
    obtain ⟨π, hπ⟩ := sameCells_perm (Finset.mem_filter.1 ht).2
    exact Finset.mem_image.2 ⟨π, Finset.mem_univ _, hπ.symm⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => wgt_nonneg t).trans ?_
  have h1 : ∀ t ∈ Finset.univ.image Φ, wgt t ≤ ((s.1 : ℕ).factorial : ℝ)⁻¹ := fun t ht => by
    obtain ⟨π, _, rfl⟩ := Finset.mem_image.1 ht
    exact le_rfl
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  have h2 : (Finset.univ.image Φ).card ≤ (s.1 : ℕ).factorial := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by exact_mod_cast Nat.factorial_pos _)]
  exact_mod_cast h2

theorem card_names_le (n : Fin (n₀ + 1)) : (Fintype.card (Names 𝒯 (ι := ι) 𝒩 n) : ℝ) ≤ (𝒩.card + 1 : ℝ) ^ n₀ := by
  classical
  have h2 : Fintype.card (Names 𝒯 (ι := ι) 𝒩 n) ≤ (𝒩.card + 1) ^ n₀ := by
    calc Fintype.card (Names 𝒯 (ι := ι) 𝒩 n) ≤ Fintype.card (Fin n → 𝒩) := Fintype.card_le_of_injective (fun p => Names.sub p) fun p q h =>
          Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
      _ = 𝒩.card ^ (n : ℕ) := by rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      _ ≤ (𝒩.card + 1) ^ (n : ℕ) := Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.lt_succ_iff.1 n.2)
  exact_mod_cast h2

/-- The number of all names. -/
theorem card_nm_le : (Fintype.card (Nm 𝒯 ι 𝒩 n₀) : ℝ) ≤ (n₀ + 1) * (𝒩.card + 1) ^ n₀ := by
  rw [Fintype.card_sigma]
  push_cast
  refine (Finset.sum_le_card_nsmul _ _ _ fun n _ => card_names_le n).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_rfl

theorem sum_wgt_le : ∑ t : Nm 𝒯 ι 𝒩 n₀, wgt t ≤ (n₀ + 1) * (𝒩.card + 1) ^ n₀ := by
  classical
  rw [Fintype.sum_sigma]
  have h1 : ∀ n : Fin (n₀ + 1), ∑ p : Names 𝒯 (ι := ι) 𝒩 n, wgt (⟨n, p⟩ : Nm 𝒯 ι 𝒩 n₀) ≤ (𝒩.card + 1 : ℝ) ^ n₀ := by
    intro n
    refine (Finset.sum_le_card_nsmul _ _ 1 fun p _ => wgt_le_one _).trans ?_
    rw [nsmul_eq_mul, mul_one, Finset.card_univ]
    exact card_names_le n
  refine (Finset.sum_le_card_nsmul _ _ _ fun n _ => h1 n).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_rfl

end names

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

theorem cov_cells {ν : Type} [Fintype ν] (D : ν → Set Plane) (z : ν → Plane) (R : ℝ) (hR : 0 ≤ R) (h : ∀ i, D i ⊆ {x | dist x (z i) ≤ R}) :
    Cov (49 * (1 + R) ^ 2 * (Fintype.card ν + 1)) (ownCells D) := (cov_balls z R hR).mono le_rfl fun x hx => h x.1 hx

/-! ### Injective renaming of the copies -/

section inj
variable {ν ν' : Type} [Fintype ν] [Fintype ν'] {e : ν → ν'}

theorem sep_inj (he : Function.Injective e) (D : ℝ) (B : Set (ν × Plane)) : SeparatedBy e D B := fun _ _ _ _ hne hβ => absurd (he hβ) hne

/-- An injective renaming is a product map for every distance. -/
theorem inj_kread {C d₀ : ℝ} (hC : 0 < C)
    (H : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (P D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → Cov P B → SeparatedBy β D B → rd T C P D ≤ 1 / 2 → KRead T ω C β P D B)
    (he : Function.Injective e) {P : ℝ} {B : Set (ν × Plane)} (hB : Cov P B) (ε : ℝ) (hε : 0 < ε) : ∃ D : ℝ, rd T C P D ≤ ε ∧ KRead T ω C e P D B ∧ rd T C (49 * (1 + D / 3) ^ 2 * P) D ≤ 1 / 2 ∧ d₀ ≤ D ∧ 0 ≤ D := by
  have hm := T.m_pos
  have hP : 1 ≤ P := hB.1
  have hlim : Tendsto (fun D : ℝ => rd T C (49 * (1 + D / 3) ^ 2 * P) D) atTop (nhds 0) := by
    have h1 : Tendsto (fun D : ℝ => (1 + D / 3) ^ 2 * Real.exp (-(T.m / 6 * D))) atTop (nhds 0) := by
      have h2 : ∀ n : ℕ, Tendsto (fun D : ℝ => D ^ n * Real.exp (-(T.m / 6) * D)) atTop (nhds 0) := fun n => by
        have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
        have h3 := this.comp (tendsto_id.const_mul_atTop (show 0 < T.m / 6 by positivity))
        have h4 := h3.const_mul (((T.m / 6) ^ n)⁻¹)
        rw [mul_zero] at h4
        refine h4.congr fun D => ?_
        simp only [Function.comp_apply, id]
        rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, neg_mul]
      have h5 := ((h2 0).add ((h2 1).const_mul (2 / 3))).add ((h2 2).const_mul (1 / 9))
      simp only [mul_zero, add_zero] at h5
      refine h5.congr fun D => ?_
      rw [neg_mul]
      ring
    have h6 := h1.const_mul (C * (49 * P))
    rw [mul_zero] at h6
    refine h6.congr fun D => ?_
    unfold rd
    ring
  obtain ⟨D, ⟨h1, h2⟩, h3⟩ := (((hlim.eventually_le_const (lt_min hε (show (0 : ℝ) < 1 / 2 by norm_num))).and (eventually_ge_atTop d₀)).and (eventually_ge_atTop (0 : ℝ))).exists
  have h5 : rd T C P D ≤ rd T C (49 * (1 + D / 3) ^ 2 * P) D := by
    unfold rd
    have : 1 ≤ 49 * (1 + D / 3) ^ 2 := by nlinarith [div_nonneg h3 (show (0 : ℝ) ≤ 3 by norm_num)]
    gcongr
    nlinarith
  exact ⟨D, h5.trans (h1.trans (min_le_left _ _)), H ν ν' e P D B h2 hB (sep_inj he D B) (h5.trans (h1.trans (min_le_right _ _))), h1.trans (min_le_right _ _), h2, h3⟩

/-- The mean over one of the copies. -/
theorem inj_copy (hω : (ω : Filter ℕ) ≤ atTop) {C d₀ : ℝ} (hC : 0 < C)
    (H : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (P D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → Cov P B → SeparatedBy β D B → rd T C P D ≤ 1 / 2 → KRead T ω C β P D B)
    (he : Function.Injective e) {P : ℝ} {B : Set (ν × Plane)} (hB : Cov P B) (a : ν) (f : S.KK ω ν) :
    S.KE ω (copyReg {e a}ᶜ) (S.Kread ω e B f) = S.Kread ω e B (S.KE ω (copyReg {a}ᶜ) f) := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  rw [zero_add]
  obtain ⟨D, h1, h2, h3, hD, hD0⟩ := inj_kread (T := T) (ω := ω) hC H he hB (ε / (‖f‖ + 1)) (by positivity)
  have h4 : KRead T ω C e (49 * (1 + D / 3) ^ 2 * P) D (nbhd (D / 3) B) := H ν ν' e _ D _ hD (hB.nbhd _ (by positivity)) (sep_inj he D _) h3
  have h5 := h2.cexp (copyReg {e a}ᶜ) f
  have h6 : liftReg e (copyReg {e a}ᶜ) = copyReg {a}ᶜ := by
    ext x
    simp only [liftReg, copyReg, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact not_congr he.eq_iff
  have h7 : S.Kread ω e (nbhd (D / 3) B) (S.KE ω (liftReg e (copyReg {e a}ᶜ)) (S.KE ω B f)) = S.Kread ω e B (S.KE ω (copyReg {a}ᶜ) f) := by
    rw [h6, (KE_copy _ B f).1, ← (KE_copy _ B f).2]
    exact h2.agree hω h4 (subset_nbhd (by positivity) B) _
  rw [h7] at h5
  refine h5.trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg f]

end inj

/-- Occupied vectors in different sets of copies are orthogonal. -/
theorem cross_zero (hω : (ω : Filter ℕ) ≤ atTop) {C d₀ : ℝ} (hC : 0 < C)
    (H : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (P D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → Cov P B → SeparatedBy β D B → rd T C P D ≤ 1 / 2 → KRead T ω C β P D B)
    {ν₁ ν₂ ν : Type} [Fintype ν₁] [Fintype ν₂] [Fintype ν] {p : ν₁ → ν} {q : ν₂ → ν} (hp : Function.Injective p) (hq : Function.Injective q) (hne : Set.range p ≠ Set.range q) {P : ℝ}
    {B₁ : Set (ν₁ × Plane)} {B₂ : Set (ν₂ × Plane)} (h1 : Cov P B₁) (h2 : Cov P B₂) {f : S.KK ω ν₁} {g : S.KK ω ν₂} (hf : KOcc f) (hg : KOcc g) : ⟪S.Kread ω p B₁ f, S.Kread ω q B₂ g⟫_ℂ = 0 := by
  -- one direction
  have key : ∀ {ν₁ ν₂ : Type} [Fintype ν₁] [Fintype ν₂] {p : ν₁ → ν} {q : ν₂ → ν} (_ : Function.Injective p) (_ : Function.Injective q) {B₁ : Set (ν₁ × Plane)} {B₂ : Set (ν₂ × Plane)} (_ : Cov P B₁) (_ : Cov P B₂)
      {f : S.KK ω ν₁} {g : S.KK ω ν₂} (_ : KOcc f) (a : ν₁), p a ∉ Set.range q → ⟪S.Kread ω p B₁ f, S.Kread ω q B₂ g⟫_ℂ = 0 := by
    intro ν₁ ν₂ _ _ p q hp hq B₁ B₂ h1 h2 f g hf a ha
    obtain ⟨D, _, h3, _⟩ := inj_kread (T := T) (ω := ω) hC H hq h2 1 one_pos
    have h4 : S.KE ω (copyReg {p a}ᶜ) (S.Kread ω q B₂ g) = S.Kread ω q B₂ g := h3.img _ (by
      rintro x ⟨i, hi, _⟩ hx
      exact ha ⟨i, hi.trans hx⟩) g
    rw [← h4, ← KE_symm, inj_copy hω hC H hp h1 a f, hf a, map_zero, inner_zero_left]
  by_cases h : ∃ a, p a ∉ Set.range q
  · obtain ⟨a, ha⟩ := h
    exact key hp hq h1 h2 hf a ha
  · push Not at h
    have h3 : ∃ b, q b ∉ Set.range p := by
      by_contra h4
      push Not at h4
      refine hne (Set.Subset.antisymm ?_ ?_)
      · rintro _ ⟨a, rfl⟩; exact h a
      · rintro _ ⟨b, rfl⟩; exact h4 b
    obtain ⟨b, hb⟩ := h3
    rw [← inner_conj_symm, key hq hp h2 h1 hg b hb, map_zero]

/-! ### The synthesis on the ultraproduct -/

section synth
variable {𝒯 : Cutting} {ι : Type} [Fintype ι] {𝒩 : Finset (ι × 𝒯.Z)} {n₀ : ℕ}

/-- The product map of a name. -/
noncomputable def Kn (S : ScalingSequence) (ω : Ultrafilter ℕ) (s : Nm 𝒯 ι 𝒩 n₀) : S.KK ω (Fin s.1) →L[ℂ] S.KK ω ι := S.Kread ω s.2.fac (ownCells s.2.cell)

/-- What the parts satisfy: `η` is the error of all product maps for the cutting. -/
structure PartsOK (T : ScalingLimit S) (ω : Ultrafilter ℕ) (C d₀ : ℝ) (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n₀ : ℕ) (P d : ℝ) : Prop where
  C_pos : 0 < C
  d_ge : d₀ ≤ d
  reads : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (P D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → Cov P B → SeparatedBy β D B → rd T C P D ≤ 1 / 2 → KRead T ω C β P D B
  cov : ∀ s : Nm 𝒯 ι 𝒩 n₀, Cov P (ownCells s.2.cell)
  sep : ∀ s : Nm 𝒯 ι 𝒩 n₀, SeparatedBy s.2.fac d (ownCells s.2.cell)
  covA : Cov P (ownCells fun x : 𝒩 => 𝒯.D x.1.2)
  sepA : SeparatedBy (fun x : 𝒩 => x.1.1) d (ownCells fun x : 𝒩 => 𝒯.D x.1.2)
  small : rd T C P d ≤ 1 / 100
  sum_small : 4 * rd T C P d * ∑ t : Nm 𝒯 ι 𝒩 n₀, wgt t ≤ 1 / 100

variable {C d₀ P d : ℝ}

theorem PartsOK.kread (h : PartsOK T ω C d₀ 𝒯 ι 𝒩 n₀ P d) (s : Nm 𝒯 ι 𝒩 n₀) : KRead T ω C s.2.fac P d (ownCells s.2.cell) :=
  h.reads _ _ _ P d _ h.d_ge (h.cov s) (h.sep s) (h.small.trans (by norm_num))

theorem PartsOK.pair_off (hω : (ω : Filter ℕ) ≤ atTop) (h : PartsOK T ω C d₀ 𝒯 ι 𝒩 n₀ P d) (s t : Nm 𝒯 ι 𝒩 n₀) (hst : ¬ SameCells s t) {f : S.KK ω (Fin s.1)} {g : S.KK ω (Fin t.1)}
    (hf : KOcc f) (hg : KOcc g) : ‖⟪Kn S ω s f, Kn S ω t g⟫_ℂ‖ ≤ 4 * rd T C P d * (‖f‖ * ‖g‖) := by
  have hA := h.reads _ _ (fun x : 𝒩 => x.1.1) P d _ h.d_ge h.covA h.sepA (h.small.trans (by norm_num))
  have hs : ∀ s : Nm 𝒯 ι 𝒩 n₀, KRead T ω C (Names.sub s.2) P d (ownCells s.2.cell) := fun s => h.reads _ _ (Names.sub s.2) P d _ h.d_ge (h.cov s) (sep_inj (Names.sub_inj s.2) d _) (h.small.trans (by norm_num))
  have hrd : 0 ≤ rd T C P d := by
    have := h.C_pos
    have h1 : 1 ≤ P := h.covA.1
    unfold rd; positivity
  have himg : ∀ (s : Nm 𝒯 ι 𝒩 n₀) (f : S.KK ω (Fin s.1)), S.KE ω (ownCells fun x : 𝒩 => 𝒯.D x.1.2) (S.Kread ω (Names.sub s.2) (ownCells s.2.cell) f) = S.Kread ω (Names.sub s.2) (ownCells s.2.cell) f := fun s f => (hs s).img _ (by
    rintro x ⟨i, hi, hx⟩
    change x.2 ∈ 𝒯.D x.1.1.2
    rw [← hi]
    exact hx) f
  have hcomp : ∀ (s : Nm 𝒯 ι 𝒩 n₀) (f : S.KK ω (Fin s.1)), Kn S ω s f = S.Kread ω (fun x : 𝒩 => x.1.1) (ownCells fun x : 𝒩 => 𝒯.D x.1.2) (S.Kread ω (Names.sub s.2) (ownCells s.2.cell) f) := fun s f =>
    ((hs s).comp hω hA (h.kread s) (fun x hx => hx) f).symm
  have hst' : Set.range (Names.sub s.2) ≠ Set.range (Names.sub t.2) := fun he => hst (by
    have e1 : ∀ s : Nm 𝒯 ι 𝒩 n₀, Set.range s.2.1 = Subtype.val '' Set.range (Names.sub s.2) := fun s => by rw [← Set.range_comp]; rfl
    exact (e1 s).trans ((congrArg _ he).trans (e1 t).symm))
  rw [hcomp s f, hcomp t g]
  have h1 := hA.inner (S.Kread ω (Names.sub s.2) (ownCells s.2.cell) f) (S.Kread ω (Names.sub t.2) (ownCells t.2.cell) g)
  rw [himg s f, himg t g, cross_zero hω h.C_pos h.reads (Names.sub_inj s.2) (Names.sub_inj t.2) hst' (h.cov s) (h.cov t) hf hg, sub_zero] at h1
  refine h1.trans ?_
  calc rd T C P d * ‖S.Kread ω (Names.sub s.2) (ownCells s.2.cell) f‖ * ‖S.Kread ω (Names.sub t.2) (ownCells t.2.cell) g‖ ≤ rd T C P d * (2 * ‖f‖) * (2 * ‖g‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ((hs s).norm f) hrd) ((hs t).norm g) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The synthesis on the ultraproduct.** -/
theorem PartsOK.synth (hω : (ω : Filter ℕ) ≤ atTop) (h : PartsOK T ω C d₀ 𝒯 ι 𝒩 n₀ P d) (f : ∀ s : Nm 𝒯 ι 𝒩 n₀, S.KK ω (Fin s.1)) (hf : ∀ s, KOcc (f s)) :
    ‖∑ s, (wgt s : ℂ) • Kn S ω s (f s)‖ ^ 2 ≤ 2 * ∑ s, wgt s * ‖f s‖ ^ 2 := by
  classical
  have hrd : 0 ≤ rd T C P d := by
    have := h.C_pos
    have h1 : 1 ≤ P := h.covA.1
    unfold rd; positivity
  have h1 := schur_sum (fun s => Kn S ω s (f s)) wgt (fun s => ‖f s‖) wgt_nonneg (fun s t : Nm 𝒯 ι 𝒩 n₀ => SameCells s t) (fun s t h => h.symm) (a := 1 + rd T C P d) (b := 4 * rd T C P d) (by positivity) (by positivity)
    (fun s t _ => ?_) (fun s t hst => h.pair_off hω s t hst (hf s) (hf t)) sum_same_le
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun s _ => mul_nonneg (wgt_nonneg s) (sq_nonneg _)))
    linarith [h.small, h.sum_small]
  · refine (norm_inner_le_norm _ _).trans ?_
    have h2 : ∀ s, ‖Kn S ω s (f s)‖ ≤ Real.sqrt (1 + rd T C P d) * ‖f s‖ := fun s => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact (h.kread s).norm_sq_le _
    calc ‖Kn S ω s (f s)‖ * ‖Kn S ω t (f t)‖ ≤ (Real.sqrt (1 + rd T C P d) * ‖f s‖) * (Real.sqrt (1 + rd T C P d) * ‖f t‖) := mul_le_mul (h2 s) (h2 t) (norm_nonneg _) (by positivity)
      _ = Real.sqrt (1 + rd T C P d) ^ 2 * (‖f s‖ * ‖f t‖) := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]

end synth

/-- The cells of a cutting are as the product maps need them. -/
theorem partsOK (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n₀ : ℕ) : ∃ C d₁ d₀ : ℝ, 0 < C ∧ 1 ≤ d₁ ∧ d₁ ≤ d₀ ∧ ∀ (𝒯 : Cutting) (s d : ℝ) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)), d₀ ≤ d → s ≤ Real.exp (2 * d ^ (1 / 10 : ℝ)) →
    𝒯.Fits s d → (𝒩.card : ℝ) ≤ Real.exp (2 * d ^ (1 / 10 : ℝ)) →
      PartsOK T ω C d₁ 𝒯 ι 𝒩 n₀ (49 * (1 + max s 0) ^ 2 * (n₀ + 𝒩.card + 1)) d ∧
        rd T C (49 * (1 + max s 0) ^ 2 * (n₀ + 𝒩.card + 1)) d * (1 + (n₀ + 1) * (𝒩.card + 1) ^ n₀) ^ 2 ≤ Real.exp (-(T.m / 12 * d)) ∧ Real.exp (-(T.m / 12 * d)) ≤ 1 / 100 := by
  have hm := T.m_pos
  obtain ⟨C, d₁, hC, hd₁, H⟩ := kread_of (S := S) (ω := ω) hIn hω
  obtain ⟨d₂, hd₂, h2⟩ := cells_small (T.m / 6) (4 * C) (by positivity) (by positivity) n₀
  refine ⟨C, d₁, max d₁ d₂, hC, hd₁, le_max_left _ _, fun 𝒯 s d ι _ 𝒩 hd hs hfit h𝒩 => ?_⟩
  obtain ⟨h3, h4⟩ := h2 d ((le_max_right _ _).trans hd)
  rw [show T.m / 6 / 2 = T.m / 12 by ring] at h3 h4
  have hE : 0 ≤ Real.exp (2 * d ^ (1 / 10 : ℝ)) := (Real.exp_pos _).le
  have h5 := h4 (max s 0) 𝒩.card (le_max_right _ _) (max_le hs hE) (Nat.cast_nonneg _) h𝒩
  set P := 49 * (1 + max s 0) ^ 2 * (n₀ + 𝒩.card + 1 : ℝ) with hP
  set M : ℝ := (n₀ + 1) * (𝒩.card + 1) ^ n₀ with hM
  have hM0 : 0 ≤ M := by positivity
  have hP0 : 0 ≤ P := by positivity
  have h6 : 4 * (rd T C P d * (1 + M) ^ 2) ≤ Real.exp (-(T.m / 12 * d)) := by
    refine le_trans (le_of_eq ?_) h5
    unfold rd
    ring
  have hrd : 0 ≤ rd T C P d := by unfold rd; positivity
  have h7 : 1 ≤ (1 + M) ^ 2 := one_le_pow₀ (by linarith)
  have h8 : 1 + M ≤ (1 + M) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have hsmall : ∀ c, 𝒯.D c ⊆ {x | dist x (𝒯.z c) ≤ max s 0} := fun c x hx => le_trans (show dist x (𝒯.z c) ≤ s from hfit.small c hx) (le_max_left _ _)
  have hn₁ : (0 : ℝ) ≤ 𝒩.card := by positivity
  have hsepA : SeparatedBy (fun x : 𝒩 => x.1.1) d (ownCells fun x : 𝒩 => 𝒯.D x.1.2) := by
    intro x hx y hy hne hβ
    have hc : x.1.1.2 ≠ y.1.1.2 := fun h => hne (Subtype.ext (Prod.ext hβ h))
    exact hfit.apart _ _ hc _ hx _ hy
  refine ⟨⟨hC, (le_max_left _ _).trans hd, H, fun t => ?_, fun t => ?_, ?_, hsepA, ?_, ?_⟩, ?_, h3⟩
  · refine (cov_cells t.2.cell t.2.base (max s 0) (le_max_right _ _) fun i => hsmall _).mono ?_ subset_rfl
    rw [Fintype.card_fin, hP]
    have h9 : ((t.1 : ℕ) : ℝ) ≤ n₀ := by exact_mod_cast Nat.lt_succ_iff.1 t.1.2
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro x hx y hy hne hβ
    have h9 : t.2.1 x.1 ≠ t.2.1 y.1 := fun h => hne (t.2.2.1 h)
    have hc : (t.2.1 x.1).2 ≠ (t.2.1 y.1).2 := fun h => h9 (Prod.ext hβ h)
    exact hfit.apart _ _ hc _ hx _ hy
  · refine (cov_cells (fun x : 𝒩 => 𝒯.D x.1.2) (fun x => 𝒯.z x.1.2) (max s 0) (le_max_right _ _) fun i => hsmall _).mono ?_ subset_rfl
    rw [Fintype.card_coe, hP]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) n₀]) (by positivity)
  · nlinarith
  · have h9 := sum_wgt_le (𝒯 := 𝒯) (𝒩 := 𝒩) (n₀ := n₀)
    calc 4 * rd T C P d * ∑ t : Nm 𝒯 ι 𝒩 n₀, wgt t ≤ 4 * rd T C P d * (1 + M) ^ 2 := by gcongr; linarith
      _ ≤ _ := by linarith
  · nlinarith [mul_nonneg hrd (show 0 ≤ (1 + M) ^ 2 by positivity)]

/-! ### The statements of the frame -/

variable (Em : T.Embedding ω)

theorem norm_back_le {ν : Type} [Fintype ν] (f : S.KK ω ν) : ‖Em.back ν f‖ ≤ ‖f‖ := by
  unfold ScalingLimit.Embedding.back
  refine (ContinuousLinearMap.le_of_opNorm_le _ ?_ f).trans_eq (one_mul _)
  rw [LinearIsometryEquiv.norm_map]
  exact LinearIsometry.norm_toContinuousLinearMap_le _

theorem back_emb {ν : Type} [Fintype ν] (v : T.HH ν) : Em.back ν (Em.emb ν v) = v := by
  refine ext_inner_left ℂ fun w => ?_
  unfold ScalingLimit.Embedding.back
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (Em.emb ν).inner_map_map w v

theorem inner_back {ν : Type} [Fintype ν] (v : T.HH ν) (f : S.KK ω ν) : ⟪v, Em.back ν f⟫_ℂ = ⟪Em.emb ν v, f⟫_ℂ := by
  unfold ScalingLimit.Embedding.back
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem readH_apply {ν ι : Type} [Fintype ν] [Fintype ι] (o : ν → ι) (D : ν → Set Plane) (y : T.HH ν) : Em.readH o D y = Em.back ι (S.Kread ω o (ownCells D) (Em.emb ν y)) := rfl

/-- The double sums of the frame as sums over all names. -/
theorem sum_names {𝒯 : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n₀ : ℕ} {X : Type} [AddCommMonoid X] [Module ℂ X] (F : ∀ n : Fin (n₀ + 1), Names 𝒯 (ι := ι) 𝒩 n → X) :
    ∑ n : Fin (n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p, F n p = ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • F s.1 s.2 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold wgt
  push_cast
  rfl

theorem sum_names_real {𝒯 : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n₀ : ℕ} (F : ∀ n : Fin (n₀ + 1), Names 𝒯 (ι := ι) 𝒩 n → ℝ) :
    ∑ n : Fin (n₀ + 1), ((n : ℕ).factorial : ℝ)⁻¹ * ∑ p, F n p = ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s * F s.1 s.2 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  rfl

/-- Room for a factor two in the exponent. -/
theorem exp_two_le (d : ℝ) (hd : 0 ≤ d) {x : ℝ} (hx : x ≤ Real.exp (d ^ (1 / 10 : ℝ))) : x ≤ Real.exp (2 * d ^ (1 / 10 : ℝ)) :=
  hx.trans (Real.exp_le_exp.2 (by linarith [Real.rpow_nonneg hd (1 / 10)]))

/-- **`synthesis_le` of `Calculus/Frame.lean`.** -/
theorem synthesis_le (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n₀ n₁ : ℕ) : ∃ d₀ : ℝ, ∀ (𝒯 : Cutting) (s d : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (𝒩 : Finset (ι × 𝒯.Z)), d₀ ≤ d → s ≤ Real.exp (d ^ (1 / 10 : ℝ)) → 𝒯.Fits s d →
    (𝒩.card : ℝ) ≤ Real.exp (d ^ (1 / 10 : ℝ)) → Fintype.card ι ≤ n₁ → ∀ y : ∀ n : Fin (n₀ + 1), Names 𝒯 (ι := ι) 𝒩 n → T.HH (Fin n), (∀ n p, T.Occupied (y n p)) →
      ‖∑ n : Fin (n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p, Em.readH p.fac p.cell (y n p)‖ ^ 2 ≤ 2 * ∑ n : Fin (n₀ + 1), ((n : ℕ).factorial : ℝ)⁻¹ * ∑ p, ‖y n p‖ ^ 2 := by
  obtain ⟨C, d₁, d₀, hC, hd₁, hd₁₀, H⟩ := partsOK (S := S) (T := T) (ω := ω) hIn.lattice hω n₀
  refine ⟨d₀, fun 𝒯 s d ι _ _ 𝒩 hd hs hfit h𝒩 _ y hy => ?_⟩
  have hd0 : 0 ≤ d := by linarith
  obtain ⟨hok, _, _⟩ := H 𝒯 s d ι 𝒩 hd (exp_two_le d hd0 hs) hfit (exp_two_le d hd0 h𝒩)
  rw [sum_names fun n p => Em.readH p.fac p.cell (y n p), sum_names_real fun n p => ‖y n p‖ ^ 2]
  have e : ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Em.readH s.2.fac s.2.cell (y s.1 s.2) = Em.back ι (∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (y s.1 s.2))) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul]; rfl
  rw [e]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_back_le Em _) 2).trans ?_
  have h1 := hok.synth hω (fun s => Em.emb _ (y s.1 s.2)) fun s => kocc_emb Em hIn.lattice hω (hy s.1 s.2)
  simpa only [LinearIsometry.norm_map] using h1

theorem occ_symm {ν : Type} [Fintype ν] (v w : T.HH ν) : ⟪T.occ v, w⟫_ℂ = ⟪v, T.occ w⟫_ℂ := by
  have h1 : ContinuousLinearMap.adjoint (occ1 T) = occ1 T := by
    symm
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_
    rw [occ1_apply, occ1_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  have h2 : ContinuousLinearMap.adjoint (T.occ (ι := ν)) = T.occ := (HT.adjoint_map _).trans (congrArg HT.map (funext fun _ => h1))
  rw [← ContinuousLinearMap.adjoint_inner_right, h2]

/-- **`parts_le` of `Calculus/Frame.lean`.** -/
theorem parts_le (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n₀ n₁ : ℕ) : ∃ d₀ : ℝ, ∀ (𝒯 : Cutting) (s d : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (𝒩 : Finset (ι × 𝒯.Z)), d₀ ≤ d → s ≤ Real.exp (d ^ (1 / 10 : ℝ)) → 𝒯.Fits s d →
    (𝒩.card : ℝ) ≤ Real.exp (d ^ (1 / 10 : ℝ)) → Fintype.card ι ≤ n₁ → ∀ v : T.HH ι, ∑ n : Fin (n₀ + 1), ((n : ℕ).factorial : ℝ)⁻¹ * ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ‖Em.part p.fac p.cell v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
  obtain ⟨d₀, H⟩ := synthesis_le Em hIn hω n₀ n₁
  refine ⟨d₀, fun 𝒯 s d ι _ _ 𝒩 hd hs hfit h𝒩 hι v => ?_⟩
  have h1 := H 𝒯 s d ι 𝒩 hd hs hfit h𝒩 hι (fun n p => Em.part p.fac p.cell v) fun n p => occupied_occ _
  set A := ∑ n : Fin (n₀ + 1), ((n : ℕ).factorial : ℝ)⁻¹ * ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ‖Em.part p.fac p.cell v‖ ^ 2 with hA
  set W := ∑ n : Fin (n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p : Names 𝒯 (ι := ι) 𝒩 n, Em.readH p.fac p.cell (Em.part p.fac p.cell v) with hW
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => sq_nonneg _)
  have h2 : ((A : ℝ) : ℂ) = ⟪v, W⟫_ℂ := by
    rw [hA, hW, inner_sum]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have e1 : ⟪v, Em.readH p.fac p.cell (Em.part p.fac p.cell v)⟫_ℂ = ⟪Em.part p.fac p.cell v, Em.part p.fac p.cell v⟫_ℂ := by
      have e2 : Em.part p.fac p.cell v = T.occ (ContinuousLinearMap.adjoint (Em.readH p.fac p.cell) v) := rfl
      have e3 : T.occ (Em.part p.fac p.cell v) = Em.part p.fac p.cell v := occupied_occ _
      rw [← ContinuousLinearMap.adjoint_inner_left]
      nth_rewrite 2 [e2]
      rw [occ_symm, e3]
    rw [e1, inner_self_eq_norm_sq_to_K]
    rfl
  have h3 : A ≤ ‖v‖ * ‖W‖ := by
    have h4 := congrArg norm h2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA0] at h4
    rw [h4]
    exact norm_inner_le_norm _ _
  have h5 : A ^ 2 ≤ ‖v‖ ^ 2 * (2 * A) := by
    calc A ^ 2 ≤ (‖v‖ * ‖W‖) ^ 2 := pow_le_pow_left₀ hA0 h3 2
      _ = ‖v‖ ^ 2 * ‖W‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  rcases hA0.eq_or_lt with h6 | h6
  · rw [← h6]; positivity
  · nlinarith

end

end IsingCompleteness.Mot
