-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Weights

/-!
# Order: monotone likelihood ratios, comparison of covariances, and the separation of two sets by pins
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open Finset (sum_congr sum_le_sum sum_mul mul_sum sum_comm sum_add_distrib sum_sub_distrib mem_univ)

theorem spin_le {p r : Bool} (h : p ≤ r) : spin p ≤ spin r := by
  cases p <;> cases r <;> first | exact absurd h (by decide) | exact le_rfl | norm_num [spin]

theorem spin_pair (p q r t : Bool) : spin p * spin q + spin r * spin t ≤
    spin (p ⊓ r) * spin (q ⊓ t) + spin (p ⊔ r) * spin (q ⊔ t) := by
  rcases le_total p r with h | h <;> rcases le_total q t with k | k <;>
    simp only [h, k, inf_of_le_left, inf_of_le_right, sup_of_le_left, sup_of_le_right] <;>
    nlinarith [mul_nonneg (sub_nonneg.2 (spin_le h)) (sub_nonneg.2 (spin_le k))]

theorem spin_lin (p r : Bool) : spin p + spin r = spin (p ⊓ r) + spin (p ⊔ r) := by
  rcases le_total p r with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h]
  · rw [inf_eq_right.2 h, sup_eq_left.2 h, add_comm]

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The lattice condition for two weights. -/
def Dom (W₁ W₂ : Row V → ℝ) : Prop := ∀ a b, W₁ a * W₂ b ≤ W₁ (a ⊓ b) * W₂ (a ⊔ b)

theorem dom_ising (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (h : V → ℝ) : Dom (isingWeight J h) (isingWeight J h) := by
  intro a b
  have e1 : (∑ x, ∑ y, J x y * (spin (a x) * spin (a y))) + (∑ x, ∑ y, J x y * (spin (b x) * spin (b y))) ≤
      (∑ x, ∑ y, J x y * (spin ((a ⊓ b) x) * spin ((a ⊓ b) y))) +
        ∑ x, ∑ y, J x y * (spin ((a ⊔ b) x) * spin ((a ⊔ b) y)) := by
    simp only [← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (spin_pair (a x) (a y) (b x) (b y)) (hJ x y)
  have e2 : (∑ x, h x * spin (a x)) + (∑ x, h x * spin (b x)) =
      (∑ x, h x * spin ((a ⊓ b) x)) + ∑ x, h x * spin ((a ⊔ b) x) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_add, ← mul_add]
    exact congrArg (fun t : ℝ => h x * t) (spin_lin (a x) (b x))
  unfold isingWeight
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith

theorem Dom.pin {W₁ W₂ : Row V → ℝ} (h₁ : ∀ σ, 0 ≤ W₁ σ) (h₂ : ∀ σ, 0 ≤ W₂ σ) (hD : Dom W₁ W₂) (B : Finset V)
    {ξ₁ ξ₂ : Row V} (hξ : ∀ x ∈ B, ξ₁ x ≤ ξ₂ x) : Dom (pinW B ξ₁ W₁) (pinW B ξ₂ W₂) := by
  intro a b
  have hr := mul_nonneg (pinW_nonneg h₁ B ξ₁ (a ⊓ b)) (pinW_nonneg h₂ B ξ₂ (a ⊔ b))
  by_cases ha : AgreeOn B ξ₁ a
  · by_cases hb : AgreeOn B ξ₂ b
    · have hc : AgreeOn B ξ₁ (a ⊓ b) := fun x hx => by
        rw [Pi.inf_apply, ← ha x hx, ← hb x hx, inf_eq_left.2 (hξ x hx)]
      have hd : AgreeOn B ξ₂ (a ⊔ b) := fun x hx => by
        rw [Pi.sup_apply, ← ha x hx, ← hb x hx, sup_eq_right.2 (hξ x hx)]
      rw [pinW_of_agree W₁ ha, pinW_of_agree W₂ hb, pinW_of_agree W₁ hc, pinW_of_agree W₂ hd]
      exact hD a b
    · rw [pinW_of_not W₂ hb, mul_zero]; exact hr
  · rw [pinW_of_not W₁ ha, zero_mul]; exact hr

theorem dom_sum {W₁ W₂ : Row V → ℝ} (h₁ : ∀ σ, 0 ≤ W₁ σ) (h₂ : ∀ σ, 0 ≤ W₂ σ) (hD : Dom W₁ W₂) {f : Row V → ℝ}
    (hf : Monotone f) : (∑ σ, W₁ σ * f σ) * (∑ σ, W₂ σ) ≤ (∑ σ, W₁ σ) * ∑ σ, W₂ σ * f σ := by
  have g0 : ∀ σ, 0 ≤ f σ - f ⊥ := fun σ => sub_nonneg.2 (hf bot_le)
  have hsh : ∀ W : Row V → ℝ, ∑ σ, W σ * (f σ - f ⊥) = (∑ σ, W σ * f σ) - (∑ σ, W σ) * f ⊥ := by
    intro W
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun σ _ => by ring
  have hk : ∀ a b, W₁ a * (f a - f ⊥) * W₂ b ≤ W₁ (a ⊓ b) * (W₂ (a ⊔ b) * (f (a ⊔ b) - f ⊥)) := by
    intro a b
    rw [mul_right_comm, ← mul_assoc]
    exact mul_le_mul (hD a b) (sub_le_sub_right (hf le_sup_left) _) (g0 a) (mul_nonneg (h₁ _) (h₂ _))
  have k : (∑ σ, W₁ σ * (f σ - f ⊥)) * (∑ σ, W₂ σ) ≤ (∑ σ, W₁ σ) * ∑ σ, W₂ σ * (f σ - f ⊥) :=
    four_functions_theorem_univ (f₁ := fun σ => W₁ σ * (f σ - f ⊥)) (f₂ := W₂) (f₃ := W₁)
      (f₄ := fun σ => W₂ σ * (f σ - f ⊥)) (fun σ => mul_nonneg (h₁ σ) (g0 σ)) h₂ h₁
      (fun σ => mul_nonneg (h₂ σ) (g0 σ)) hk
  rw [hsh, hsh] at k
  nlinarith [k]

theorem dom_mean {W₁ W₂ : Row V → ℝ} (h₁ : ∀ σ, 0 ≤ W₁ σ) (h₂ : ∀ σ, 0 ≤ W₂ σ) (hD : Dom W₁ W₂)
    (z₁ : 0 < ∑ σ, W₁ σ) (z₂ : 0 < ∑ σ, W₂ σ) {f : Row V → ℝ} (hf : Monotone f) : meanW W₁ f ≤ meanW W₂ f := by
  unfold meanW
  rw [div_le_div_iff₀ z₁ z₂]
  exact (dom_sum h₁ h₂ hD hf).trans_eq (mul_comm _ _)

/-- The conditional mean of an increasing function increases with the pinned spins. -/
theorem cmean_mono (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (h : V → ℝ) (P : Finset V) {f : Row V → ℝ} (hf : Monotone f)
    {σ σ' : Row V} (hσ : ∀ x ∈ P, σ x ≤ σ' x) : cmean P (isingWeight J h) f σ ≤ cmean P (isingWeight J h) f σ' := by
  have hp : ∀ σ, 0 < isingWeight J h σ := fun _ => Real.exp_pos _
  have h0 : ∀ σ, 0 ≤ isingWeight J h σ := fun σ => (hp σ).le
  exact dom_mean (pinW_nonneg h0 P σ) (pinW_nonneg h0 P σ') ((dom_ising J hJ h).pin h0 h0 P hσ)
    (pinW_sum_pos hp P σ) (pinW_sum_pos hp P σ') hf

/-! ### Likelihood ratios -/

/-- The indicator of the pattern `a` on `A`. -/
noncomputable def pat (A : Finset V) (a σ : Row V) : ℝ := if AgreeOn A a σ then 1 else 0

theorem pat_nonneg (A : Finset V) (a σ : Row V) : 0 ≤ pat A a σ := by unfold pat; split_ifs <;> norm_num

theorem mul_pat (W : Row V → ℝ) (A : Finset V) (a σ : Row V) : W σ * pat A a σ = pinW A a W σ := by
  unfold pat pinW; split_ifs <;> simp

theorem meanW_pat (W : Row V → ℝ) (A : Finset V) (a : Row V) :
    meanW W (pat A a) = (∑ σ, pinW A a W σ) / ∑ σ, W σ := by
  unfold meanW
  exact congrArg (fun u : ℝ => u / _) (sum_congr rfl fun σ _ => mul_pat W A a σ)

theorem meanW_pat_pos {W : Row V → ℝ} (hW : ∀ σ, 0 < W σ) (A : Finset V) (a : Row V) : 0 < meanW W (pat A a) := by
  rw [meanW_pat]
  have := pinW_sum_pos hW ∅ a
  rw [pinW_empty] at this
  exact div_pos (pinW_sum_pos hW A a) this

/-- The quotient of the conditional probability of the pattern `a`, given the spins on `P`, and its probability. -/
noncomputable def lik (P A : Finset V) (W : Row V → ℝ) (a σ : Row V) : ℝ :=
  cmean P W (pat A a) σ / meanW W (pat A a)

/-- **The likelihood ratios are monotone.** -/
theorem lik_ratio (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (h : V → ℝ) (P A : Finset V) {a a' σ σ' : Row V}
    (ha : ∀ x ∈ A, a x ≤ a' x) (hσ : ∀ x ∈ P, σ x ≤ σ' x) :
    lik P A (isingWeight J h) a σ' * lik P A (isingWeight J h) a' σ ≤
      lik P A (isingWeight J h) a σ * lik P A (isingWeight J h) a' σ' := by
  set W := isingWeight J h with hWdef
  have hp : ∀ σ, 0 < W σ := fun _ => Real.exp_pos _
  have h0 : ∀ σ, 0 ≤ W σ := fun σ => (hp σ).le
  have key : (∑ ρ, pinW A a (pinW P σ' W) ρ) * (∑ ρ, pinW A a' (pinW P σ W) ρ) ≤
      (∑ ρ, pinW A a (pinW P σ W) ρ) * ∑ ρ, pinW A a' (pinW P σ' W) ρ := by
    refine four_functions_theorem_univ (f₁ := pinW A a (pinW P σ' W)) (f₂ := pinW A a' (pinW P σ W))
      (f₃ := pinW A a (pinW P σ W)) (f₄ := pinW A a' (pinW P σ' W))
      (fun ρ => pinW_nonneg (pinW_nonneg h0 _ _) _ _ ρ) (fun ρ => pinW_nonneg (pinW_nonneg h0 _ _) _ _ ρ)
      (fun ρ => pinW_nonneg (pinW_nonneg h0 _ _) _ _ ρ) (fun ρ => pinW_nonneg (pinW_nonneg h0 _ _) _ _ ρ) fun x y => ?_
    have hr := mul_nonneg (pinW_nonneg (pinW_nonneg h0 P σ) A a (x ⊓ y)) (pinW_nonneg (pinW_nonneg h0 P σ') A a' (x ⊔ y))
    by_cases h1 : AgreeOn A a x ∧ AgreeOn P σ' x ∧ AgreeOn A a' y ∧ AgreeOn P σ y
    · obtain ⟨h1, h2, h3, h4⟩ := h1
      have e1 : AgreeOn A a (x ⊓ y) := fun z hz => by
        rw [Pi.inf_apply, ← h1 z hz, ← h3 z hz, inf_eq_left.2 (ha z hz)]
      have e2 : AgreeOn P σ (x ⊓ y) := fun z hz => by
        rw [Pi.inf_apply, ← h2 z hz, ← h4 z hz, inf_eq_right.2 (hσ z hz)]
      have e3 : AgreeOn A a' (x ⊔ y) := fun z hz => by
        rw [Pi.sup_apply, ← h1 z hz, ← h3 z hz, sup_eq_right.2 (ha z hz)]
      have e4 : AgreeOn P σ' (x ⊔ y) := fun z hz => by
        rw [Pi.sup_apply, ← h2 z hz, ← h4 z hz, sup_eq_left.2 (hσ z hz)]
      rw [pinW_of_agree _ h1, pinW_of_agree _ h2, pinW_of_agree _ h3, pinW_of_agree _ h4, pinW_of_agree _ e1,
        pinW_of_agree _ e2, pinW_of_agree _ e3, pinW_of_agree _ e4]
      exact dom_ising J hJ h x y
    · refine Eq.trans_le ?_ hr
      by_cases h2 : AgreeOn A a x
      · by_cases h3 : AgreeOn P σ' x
        · by_cases h4 : AgreeOn A a' y
          · rw [pinW_of_agree _ h4, pinW_of_not W fun h5 => h1 ⟨h2, h3, h4, h5⟩, mul_zero]
          · rw [pinW_of_not _ h4, mul_zero]
        · rw [pinW_of_agree _ h2, pinW_of_not W h3, zero_mul]
      · rw [pinW_of_not _ h2, zero_mul]
  unfold lik cmean
  have hpa := meanW_pat_pos hp A a
  have hpa' := meanW_pat_pos hp A a'
  rw [div_mul_div_comm, div_mul_div_comm]
  refine div_le_div_of_nonneg_right ?_ (mul_pos hpa hpa').le
  rw [meanW_pat, meanW_pat, meanW_pat, meanW_pat, div_mul_div_comm, div_mul_div_comm,
    mul_comm (∑ ρ, pinW P σ' W ρ) (∑ ρ, pinW P σ W ρ)]
  exact div_le_div_of_nonneg_right key
    (mul_pos (pinW_sum_pos hp P σ) (pinW_sum_pos hp P σ')).le

/-- The increasing function to which all likelihood ratios are compared. -/
noncomputable def extr (P A : Finset V) (W : Row V → ℝ) (σ : Row V) : ℝ :=
  lik P A W (fun _ => true) σ - lik P A W (fun _ => false) σ

theorem lik_step (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (h : V → ℝ) (P A : Finset V) (K : ℝ)
    (hlo : ∀ a σ, Real.exp (-K) ≤ lik P A (isingWeight J h) a σ) (hhi : ∀ a σ, lik P A (isingWeight J h) a σ ≤ Real.exp K)
    (a : Row V) {σ σ' : Row V} (hσ : σ ≤ σ') :
    |lik P A (isingWeight J h) a σ' - lik P A (isingWeight J h) a σ| ≤
      Real.exp (2 * K) * (extr P A (isingWeight J h) σ' - extr P A (isingWeight J h) σ) := by
  have hp : ∀ σ, 0 < isingWeight J h σ := fun _ => Real.exp_pos _
  unfold extr
  set r := lik P A (isingWeight J h) with hr
  have h1 := lik_ratio J hJ h P A (a := a) (a' := fun _ => true) (fun x _ => Bool.le_true _) fun x _ => hσ x
  have h2 := lik_ratio J hJ h P A (a := fun _ => false) (a' := a) (fun x _ => Bool.false_le _) fun x _ => hσ x
  rw [← hr] at h1 h2
  have ht : r (fun _ => true) σ ≤ r (fun _ => true) σ' := by
    refine div_le_div_of_nonneg_right (cmean_mono J hJ h P (fun ρ ρ' hρ => ?_) fun x _ => hσ x) (meanW_pat_pos hp A _).le
    unfold pat
    split_ifs with k1 k2 k2
    · exact le_rfl
    · exact absurd (fun x hx => (top_le_iff.1 ((k1 x hx).le.trans (hρ x))).symm) k2
    · norm_num
    · exact le_rfl
  have hb : r (fun _ => false) σ' ≤ r (fun _ => false) σ := by
    have := cmean_mono J hJ h P (f := fun ρ => -pat A (fun _ => false) ρ) (fun ρ ρ' hρ => ?_) fun x _ => hσ x
    · refine div_le_div_of_nonneg_right ?_ (meanW_pat_pos hp A _).le
      have e : ∀ ρ, cmean P (isingWeight J h) (fun ρ => -pat A (fun _ => false) ρ) ρ =
          -cmean P (isingWeight J h) (pat A fun _ => false) ρ := fun ρ => by
        unfold cmean
        have := meanW_const_mul (pinW P ρ (isingWeight J h)) (pat A fun _ => false) (-1)
        simpa only [neg_one_mul] using this
      rw [e, e] at this
      exact neg_le_neg_iff.1 this
    · unfold pat
      dsimp only
      split_ifs with k1 k2 k2
      · exact le_rfl
      · norm_num
      · exact absurd (fun x hx => (le_bot_iff.1 ((hρ x).trans (k2 x hx).ge)).symm) k1
      · exact le_rfl
  have hK : Real.exp (2 * K) * Real.exp (-K) = Real.exp K := by rw [← Real.exp_add]; congr 1; ring
  have pt := (Real.exp_pos (-K)).trans_le (hlo (fun _ => true) σ)
  have pb := (Real.exp_pos (-K)).trans_le (hlo (fun _ => false) σ)
  have hEt : r a σ ≤ Real.exp (2 * K) * r (fun _ => true) σ := by
    refine (hhi a σ).trans ?_
    rw [← hK]
    exact mul_le_mul_of_nonneg_left (hlo _ _) (Real.exp_pos _).le
  have hEb : r a σ ≤ Real.exp (2 * K) * r (fun _ => false) σ := by
    refine (hhi a σ).trans ?_
    rw [← hK]
    exact mul_le_mul_of_nonneg_left (hlo _ _) (Real.exp_pos _).le
  have u1 : r a σ' - r a σ ≤ Real.exp (2 * K) * (r (fun _ => true) σ' - r (fun _ => true) σ) := by
    have : (r a σ' - r a σ) * r (fun _ => true) σ ≤
        Real.exp (2 * K) * (r (fun _ => true) σ' - r (fun _ => true) σ) * r (fun _ => true) σ := by
      have := mul_le_mul_of_nonneg_right hEt (sub_nonneg.2 ht)
      nlinarith
    exact le_of_mul_le_mul_right this pt
  have u2 : r a σ - r a σ' ≤ Real.exp (2 * K) * (r (fun _ => false) σ - r (fun _ => false) σ') := by
    have : (r a σ - r a σ') * r (fun _ => false) σ ≤
        Real.exp (2 * K) * (r (fun _ => false) σ - r (fun _ => false) σ') * r (fun _ => false) σ := by
      have := mul_le_mul_of_nonneg_right hEb (sub_nonneg.2 hb)
      nlinarith
    exact le_of_mul_le_mul_right this pb
  have v1 := mul_nonneg (Real.exp_pos (2 * K)).le (sub_nonneg.2 ht)
  have v2 := mul_nonneg (Real.exp_pos (2 * K)).le (sub_nonneg.2 hb)
  rw [abs_le]
  constructor <;> nlinarith

theorem lik_congr (P A : Finset V) (W : Row V → ℝ) (a : Row V) {σ τ : Row V} (h : AgreeOn P σ τ) :
    lik P A W a σ = lik P A W a τ := by unfold lik; rw [cmean_congr P W _ h]

theorem extr_congr (P A : Finset V) (W : Row V → ℝ) {σ τ : Row V} (h : AgreeOn P σ τ) :
    extr P A W σ = extr P A W τ := by unfold extr; rw [lik_congr P A W _ h, lik_congr P A W _ h]

theorem extr_mono (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (h : V → ℝ) (P A : Finset V) (K : ℝ)
    (hlo : ∀ a σ, Real.exp (-K) ≤ lik P A (isingWeight J h) a σ)
    (hhi : ∀ a σ, lik P A (isingWeight J h) a σ ≤ Real.exp K) : Monotone (extr P A (isingWeight J h)) := by
  intro σ σ' hσ
  have := (abs_nonneg _).trans (lik_step J hJ h P A K hlo hhi (fun _ => true) hσ)
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this (Real.exp_pos _))

theorem abs_extr_le (P A : Finset V) (W : Row V → ℝ) (K : ℝ) (hlo : ∀ a σ, Real.exp (-K) ≤ lik P A W a σ)
    (hhi : ∀ a σ, lik P A W a σ ≤ Real.exp K) (σ : Row V) : |extr P A W σ| ≤ Real.exp K := by
  unfold extr
  have h1 := hlo (fun _ => true) σ
  have h2 := hlo (fun _ => false) σ
  have h3 := hhi (fun _ => true) σ
  have h4 := hhi (fun _ => false) σ
  have h5 := Real.exp_pos (-K)
  rw [abs_le]
  constructor <;> linarith

/-- **Comparison of covariances**: if `M F ± f` and `M G ± g` are increasing, then `|Cov(f, g)| ≤ M² Cov(F, G)` in every ferromagnet. -/
theorem cov_compare (J : V → V → ℝ) (hsymm : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) (h : V → ℝ) (M : ℝ)
    (f g F G : Row V → ℝ) (hf : ∀ σ σ', σ ≤ σ' → |f σ' - f σ| ≤ M * (F σ' - F σ))
    (hg : ∀ σ σ', σ ≤ σ' → |g σ' - g σ| ≤ M * (G σ' - G σ)) :
    |covW (isingWeight J h) f g| ≤ M ^ 2 * covW (isingWeight J h) F G := by
  set W := isingWeight J h with hW
  have assoc : ∀ f g : Row V → ℝ, Monotone f → Monotone g → 0 ≤ covW W f g := by
    intro f g hf hg
    have := pinned_association J hsymm hJ h ∅ (fun _ => true) f g hf hg
    rw [pinW_empty] at this
    exact sub_nonneg.2 this
  have hexp : ∀ s t : ℝ, covW W (fun σ => M * F σ + s * f σ) (fun σ => M * G σ + t * g σ) =
      M ^ 2 * covW W F G + s * t * covW W f g + M * t * covW W F g + M * s * covW W f G := by
    intro s t
    unfold covW
    have e : (fun σ => (M * F σ + s * f σ) * (M * G σ + t * g σ)) = fun σ =>
        (M ^ 2 * (F σ * G σ) + s * t * (f σ * g σ)) + (M * t * (F σ * g σ) + M * s * (f σ * G σ)) := by
      funext σ; ring
    rw [e]
    simp only [meanW_add, meanW_const_mul]
    ring
  have hm : ∀ (f F : Row V → ℝ), (∀ σ σ', σ ≤ σ' → |f σ' - f σ| ≤ M * (F σ' - F σ)) → ∀ s : ℝ, |s| ≤ 1 →
      Monotone fun σ => M * F σ + s * f σ := by
    intro f F hf s hs σ σ' hσ
    have h1 := hf σ σ' hσ
    have h2 : |s * (f σ' - f σ)| ≤ M * (F σ' - F σ) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans h1
    have h3 := neg_abs_le (s * (f σ' - f σ))
    dsimp only
    linarith
  have a1 := assoc _ _ (hm f F hf 1 (by norm_num)) (hm g G hg 1 (by norm_num))
  have a2 := assoc _ _ (hm f F hf (-1) (by norm_num)) (hm g G hg (-1) (by norm_num))
  have a3 := assoc _ _ (hm f F hf 1 (by norm_num)) (hm g G hg (-1) (by norm_num))
  have a4 := assoc _ _ (hm f F hf (-1) (by norm_num)) (hm g G hg 1 (by norm_num))
  rw [hexp] at a1 a2 a3 a4
  rw [abs_le]
  constructor <;> linarith

/-! ### Separation -/

/-- The row that is `σ` on `C` and `τ` elsewhere. -/
def mixRow (C : V → Prop) [DecidablePred C] (σ τ : Row V) : Row V := fun x => if C x then σ x else τ x

/-- **Separation**: if the pins on `P` separate `C` from its complement, then functions of the two sides are independent. -/
theorem sep_mean (J : V → V → ℝ) (h : V → ℝ) (P : Finset V) (η : Row V) (C : V → Prop) [DecidablePred C]
    (hJ : ∀ x y, x ∉ P → y ∉ P → C x → ¬ C y → J x y = 0 ∧ J y x = 0) (F G : Row V → ℝ)
    (hF : ∀ σ τ : Row V, (∀ x, C x ∨ x ∈ P → σ x = τ x) → F σ = F τ)
    (hG : ∀ σ τ : Row V, (∀ x, ¬ C x ∨ x ∈ P → σ x = τ x) → G σ = G τ) :
    meanW (pinW P η (isingWeight J h)) (fun σ => F σ * G σ) =
      meanW (pinW P η (isingWeight J h)) F * meanW (pinW P η (isingWeight J h)) G := by
  set W := isingWeight J h with hW
  have hp : ∀ σ, 0 < W σ := fun _ => Real.exp_pos _
  set U := pinW P η W with hU
  have hz : 0 < ∑ σ, U σ := pinW_sum_pos hp P η
  have hmm : ∀ σ τ : Row V, mixRow C (mixRow C σ τ) (mixRow C τ σ) = σ := by
    intro σ τ; funext x; unfold mixRow; by_cases hx : C x <;> simp [hx]
  let sw : Row V × Row V ≃ Row V × Row V :=
    { toFun := fun q => (mixRow C q.1 q.2, mixRow C q.2 q.1)
      invFun := fun q => (mixRow C q.1 q.2, mixRow C q.2 q.1)
      left_inv := fun q => Prod.ext (hmm q.1 q.2) (hmm q.2 q.1)
      right_inv := fun q => Prod.ext (hmm q.1 q.2) (hmm q.2 q.1) }
  have hWm : ∀ σ τ : Row V, AgreeOn P η σ → AgreeOn P η τ → W (mixRow C σ τ) * W (mixRow C τ σ) = W σ * W τ := by
    intro σ τ hσ hτ
    simp only [hW, isingWeight, ← Real.exp_add]
    congr 1
    have e1 : (∑ x, ∑ y, J x y * (spin (mixRow C σ τ x) * spin (mixRow C σ τ y))) +
        (∑ x, ∑ y, J x y * (spin (mixRow C τ σ x) * spin (mixRow C τ σ y))) =
        (∑ x, ∑ y, J x y * (spin (σ x) * spin (σ y))) + ∑ x, ∑ y, J x y * (spin (τ x) * spin (τ y)) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      have key : ∀ z ∈ P, σ z = τ z := fun z hz => (hσ z hz).symm.trans (hτ z hz)
      unfold mixRow
      by_cases hx : C x <;> by_cases hy : C y <;> simp only [hx, hy, if_true, if_false]
      · by_cases px : x ∈ P
        · rw [key x px]; ring
        · by_cases py : y ∈ P
          · rw [key y py]
          · rw [(hJ x y px py hx hy).1, zero_mul, zero_mul, zero_mul, zero_mul]
      · by_cases px : x ∈ P
        · rw [key x px]
        · by_cases py : y ∈ P
          · rw [key y py]; ring
          · rw [(hJ y x py px hy hx).2, zero_mul, zero_mul, zero_mul, zero_mul]
      · ring
    have e2 : (∑ x, h x * spin (mixRow C σ τ x)) + (∑ x, h x * spin (mixRow C τ σ x)) =
        (∑ x, h x * spin (σ x)) + ∑ x, h x * spin (τ x) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      unfold mixRow
      by_cases hx : C x <;> simp only [hx, if_true, if_false]
      ring
    linarith
  have hag : ∀ σ τ : Row V, AgreeOn P η σ → AgreeOn P η τ → AgreeOn P η (mixRow C σ τ) := by
    intro σ τ hσ hτ x hx
    unfold mixRow
    split_ifs
    exacts [hσ x hx, hτ x hx]
  have hUm : ∀ σ τ : Row V, U (mixRow C σ τ) * U (mixRow C τ σ) = U σ * U τ := by
    intro σ τ
    by_cases h1 : AgreeOn P η σ ∧ AgreeOn P η τ
    · rw [hU, pinW_of_agree _ h1.1, pinW_of_agree _ h1.2, pinW_of_agree _ (hag σ τ h1.1 h1.2),
        pinW_of_agree _ (hag τ σ h1.2 h1.1)]
      exact hWm σ τ h1.1 h1.2
    · have h2 : ¬ (AgreeOn P η (mixRow C σ τ) ∧ AgreeOn P η (mixRow C τ σ)) := fun h3 => h1
        ⟨by have := hag _ _ h3.1 h3.2; rwa [hmm] at this, by have := hag _ _ h3.2 h3.1; rwa [hmm] at this⟩
      have zero : ∀ σ τ : Row V, ¬ (AgreeOn P η σ ∧ AgreeOn P η τ) → U σ * U τ = 0 := by
        intro σ τ h3
        by_cases h4 : AgreeOn P η σ
        · rw [hU, pinW_of_not W fun h5 => h3 ⟨h4, h5⟩, mul_zero]
        · rw [hU, pinW_of_not W h4, zero_mul]
      rw [zero _ _ h1, zero _ _ h2]
  have hFG : ∀ σ τ : Row V, U σ * U τ ≠ 0 → F (mixRow C σ τ) = F σ ∧ G (mixRow C σ τ) = G τ := by
    intro σ τ hne
    have h1 := agree_of_pinW_ne (left_ne_zero_of_mul hne)
    have h2 := agree_of_pinW_ne (right_ne_zero_of_mul hne)
    constructor
    · refine hF _ _ fun x hx => ?_
      unfold mixRow
      split_ifs with hc
      · rfl
      · exact (h2 x (hx.resolve_left hc)).symm.trans (h1 x (hx.resolve_left hc))
    · refine hG _ _ fun x hx => ?_
      unfold mixRow
      split_ifs with hc
      · exact (h1 x (hx.resolve_left (not_not.2 hc))).symm.trans (h2 x (hx.resolve_left (not_not.2 hc)))
      · rfl
  have main : (∑ σ, U σ * (F σ * G σ)) * (∑ σ, U σ) = (∑ σ, U σ * F σ) * ∑ σ, U σ * G σ := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
      ← Equiv.sum_comp sw]
    refine sum_congr rfl fun q _ => ?_
    change U (mixRow C q.1 q.2) * (F (mixRow C q.1 q.2) * G (mixRow C q.1 q.2)) * U (mixRow C q.2 q.1) = _
    rw [mul_right_comm, hUm]
    by_cases hne : U q.1 * U q.2 = 0
    · rw [hne, zero_mul, mul_mul_mul_comm, hne, zero_mul]
    · rw [(hFG _ _ hne).1, (hFG _ _ hne).2]; ring
  unfold meanW
  rw [div_mul_div_comm, div_eq_div_iff hz.ne' (mul_pos hz hz).ne']
  linear_combination (∑ σ, U σ) * main

end

end ReadingsAux
end IsingCompleteness
