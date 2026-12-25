-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Defs.Screening

/-!
# Griffiths' inequalities, by two copies of the spins

Monotonicity of the correlations under embeddings of finite ferromagnets, and the comparison of a spin with its mirror image.
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators

theorem spin_mul_spin_self (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num [spin]

theorem abs_spin (b : Bool) : |spin b| = 1 := by cases b <;> norm_num [spin]

theorem spin_beq (a b : Bool) : spin (a == b) = spin a * spin b := by
  cases a <;> cases b <;> norm_num [spin]

/-- The pointwise product of two rows. -/
def mulRow {V : Type} (σ τ : Row V) : Row V := fun x => σ x == τ x

theorem spin_mulRow {V : Type} (σ τ : Row V) (x : V) : spin (mulRow σ τ x) = spin (σ x) * spin (τ x) :=
  spin_beq _ _

/-- Multiplication by a row, as a bijection. -/
def mulRowEquiv {V : Type} (σ : Row V) : Row V ≃ Row V where
  toFun := mulRow σ
  invFun := mulRow σ
  left_inv τ := by funext x; simp only [mulRow]; cases σ x <;> cases τ x <;> rfl
  right_inv τ := by funext x; simp only [mulRow]; cases σ x <;> cases τ x <;> rfl

section ferro
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The product of the spins in `A`. -/
noncomputable def walsh (A : Finset V) (σ : Row V) : ℝ := ∏ x, if x ∈ A then spin (σ x) else 1

theorem walsh_mul (A B : Finset V) (σ : Row V) : walsh A σ * walsh B σ = walsh (symmDiff A B) σ := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [Finset.mem_symmDiff, hA, hB, spin_mul_spin_self]

theorem sum_walsh_nonneg (A : Finset V) : 0 ≤ ∑ σ : Row V, walsh A σ := by
  unfold walsh
  have := Fintype.prod_sum (fun (x : V) (b : Bool) => if x ∈ A then spin b else 1)
  rw [← this]
  refine Finset.prod_nonneg fun x _ => ?_
  by_cases hA : x ∈ A <;> simp [hA, spin]

/-- Combinations of products of spins with coefficients that are not negative. -/
def Ferro (f : Row V → ℝ) : Prop := ∃ c : Finset V → ℝ, (∀ A, 0 ≤ c A) ∧ ∀ σ, f σ = ∑ A, c A * walsh A σ

theorem Ferro.sum_nonneg {f : Row V → ℝ} (hf : Ferro f) : 0 ≤ ∑ σ, f σ := by
  obtain ⟨c, hc, h⟩ := hf
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun A _ => ?_
  rw [← Finset.mul_sum]
  exact mul_nonneg (hc A) (sum_walsh_nonneg A)

theorem Ferro.mul {f g : Row V → ℝ} (hf : Ferro f) (hg : Ferro g) : Ferro fun σ => f σ * g σ := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨d, hd, k⟩ := hg
  refine ⟨fun C => ∑ A, c A * d (symmDiff A C), fun C => Finset.sum_nonneg fun A _ => mul_nonneg (hc A) (hd _),
    fun σ => ?_⟩
  change f σ * g σ = _
  rw [h, k, Finset.sum_mul]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv ⟨fun B => symmDiff A B, fun B => symmDiff A B, fun B => symmDiff_symmDiff_cancel_left A B,
    fun B => symmDiff_symmDiff_cancel_left A B⟩ _ _ fun B => ?_
  simp only [Equiv.coe_fn_mk, symmDiff_symmDiff_cancel_left]
  rw [← walsh_mul]
  ring

theorem Ferro.add {f g : Row V → ℝ} (hf : Ferro f) (hg : Ferro g) : Ferro fun σ => f σ + g σ := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨d, hd, k⟩ := hg
  refine ⟨fun C => c C + d C, fun C => add_nonneg (hc C) (hd C), fun σ => ?_⟩
  change f σ + g σ = _
  rw [h, k, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun A _ => by ring

theorem ferro_walsh (A : Finset V) {c : ℝ} (hc : 0 ≤ c) : Ferro fun σ => c * walsh A σ := by
  refine ⟨fun B => if B = A then c else 0, fun B => by dsimp only; split_ifs <;> simp [hc], fun σ => ?_⟩
  simp

theorem ferro_const {c : ℝ} (hc : 0 ≤ c) : Ferro fun _ : Row V => c := by
  have := ferro_walsh (V := V) ∅ hc
  simpa [walsh] using this

theorem ferro_spin (x : V) : Ferro fun σ : Row V => spin (σ x) := by
  have := ferro_walsh (V := V) {x} zero_le_one
  simpa [walsh] using this

theorem Ferro.prod {ι : Type*} (s : Finset ι) (f : ι → Row V → ℝ) (hf : ∀ i ∈ s, Ferro (f i)) :
    Ferro fun σ => ∏ i ∈ s, f i σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ferro_const (V := V) zero_le_one
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem exp_spin_pair (c : ℝ) (a b : Bool) :
    Real.exp (c * (spin a * spin b)) = Real.cosh c + Real.sinh c * (spin a * spin b) := by
  cases a <;> cases b <;> simp [spin, Real.cosh_add_sinh, ← Real.cosh_sub_sinh, sub_eq_add_neg]

theorem ferro_exp (x y : V) {c : ℝ} (hc : 0 ≤ c) :
    Ferro fun σ : Row V => Real.exp (c * (spin (σ x) * spin (σ y))) := by
  simp only [exp_spin_pair]
  exact (ferro_const (Real.cosh_pos c).le).add
    ((ferro_const (Real.sinh_nonneg_iff.2 hc)).mul ((ferro_spin x).mul (ferro_spin y)))

theorem ferro_exp_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (x y : ι → V) (hc : ∀ i ∈ s, 0 ≤ c i) :
    Ferro fun σ : Row V => Real.exp (∑ i ∈ s, c i * (spin (σ (x i)) * spin (σ (y i)))) := by
  simp only [Real.exp_sum]
  exact Ferro.prod s _ fun i hi => ferro_exp _ _ (hc i hi)

end ferro

theorem abs_prod_spin_le {ι V : Type} (s : Finset ι) (i : ι → V) (τ : Row V) : |∏ l ∈ s, spin (τ (i l))| ≤ 1 := by
  rw [Finset.abs_prod]
  exact (Finset.prod_eq_one fun l _ => abs_spin _).le

theorem isingWeight_zero {V : Type} [Fintype V] (J : V → V → ℝ) (σ : Row V) :
    isingWeight J 0 σ = Real.exp (∑ p : V × V, J p.1 p.2 / 2 * (spin (σ p.1) * spin (σ p.2))) := by
  unfold isingWeight
  rw [Fintype.sum_prod_type]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem isingSum_pos {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (h : V → ℝ) :
    0 < ∑ σ, isingWeight J h σ :=
  Finset.sum_pos (fun σ _ => Real.exp_pos _) ⟨fun _ => true, Finset.mem_univ _⟩

/-- **Griffiths' inequality for embeddings**: the correlations increase if a finite ferromagnet is embedded in a larger one with larger couplings. -/
theorem griffiths_embed {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] (e : V → V')
    (he : Function.Injective e) (J : V → V → ℝ) (J' : V' → V' → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (hJ' : ∀ x y, 0 ≤ J' x y)
    (hle : ∀ x y, J x y ≤ J' (e x) (e y)) {ι : Type} (s : Finset ι) (i : ι → V) :
    meanW (isingWeight J 0) (fun σ => ∏ l ∈ s, spin (σ (i l))) ≤
      meanW (isingWeight J' 0) (fun σ => ∏ l ∈ s, spin (σ (e (i l)))) := by
  unfold meanW
  rw [div_le_div_iff₀ (isingSum_pos J 0) (isingSum_pos J' 0), ← sub_nonneg]
  have key : (∑ σ', isingWeight J' 0 σ' * ∏ l ∈ s, spin (σ' (e (i l)))) * (∑ σ, isingWeight J 0 σ) -
      (∑ σ, isingWeight J 0 σ * ∏ l ∈ s, spin (σ (i l))) * ∑ σ', isingWeight J' 0 σ' =
      ∑ τ : Row V, (1 - ∏ l ∈ s, spin (τ (i l))) * ∑ σ' : Row V', (∏ l ∈ s, spin (σ' (e (i l)))) *
        (isingWeight J' 0 σ' * isingWeight J 0 (mulRow (fun x => σ' (e x)) τ)) := by
    rw [mul_comm (∑ σ, isingWeight J 0 σ * _), Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Row V)))]
    refine Finset.sum_congr rfl fun σ' _ => ?_
    rw [← Finset.sum_sub_distrib]
    symm
    refine Fintype.sum_equiv (mulRowEquiv fun x => σ' (e x)) _ _ fun τ => ?_
    simp only [mulRowEquiv, Equiv.coe_fn_mk, spin_mulRow, Finset.prod_mul_distrib]
    ring
  rw [key]
  refine Finset.sum_nonneg fun τ _ => mul_nonneg (sub_nonneg.2 ((le_abs_self _).trans (abs_prod_spin_le s i τ))) ?_
  let E : V × V ↪ V' × V' := ⟨fun p => (e p.1, e p.2), fun p q h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (he h.1) (he h.2)⟩
  have hw : ∀ σ' : Row V', isingWeight J' 0 σ' * isingWeight J 0 (mulRow (fun x => σ' (e x)) τ) =
      Real.exp (∑ q ∈ (Finset.univ.map E)ᶜ, J' q.1 q.2 / 2 * (spin (σ' q.1) * spin (σ' q.2))) *
      Real.exp (∑ p : V × V, (J' (e p.1) (e p.2) + J p.1 p.2 * (spin (τ p.1) * spin (τ p.2))) / 2 *
        (spin (σ' (e p.1)) * spin (σ' (e p.2)))) := by
    intro σ'
    rw [isingWeight_zero, isingWeight_zero, ← Finset.sum_compl_add_sum (Finset.univ.map E), Finset.sum_map,
      ← Real.exp_add, ← Real.exp_add, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg Real.exp (congrArg₂ _ rfl (Finset.sum_congr rfl fun p _ => ?_))
    change J' (e p.1) (e p.2) / 2 * (spin (σ' (e p.1)) * spin (σ' (e p.2))) + _ = _
    simp only [spin_mulRow]
    ring
  simp only [hw]
  refine Ferro.sum_nonneg (Ferro.mul (Ferro.prod s _ fun l _ => ferro_spin _) (Ferro.mul ?_ ?_))
  · exact ferro_exp_sum _ _ _ _ fun q _ => div_nonneg (hJ' _ _) two_pos.le
  · refine ferro_exp_sum _ _ _ _ fun p _ => div_nonneg ?_ two_pos.le
    have h1 : |J p.1 p.2 * (spin (τ p.1) * spin (τ p.2))| = J p.1 p.2 := by
      rw [abs_mul, abs_mul, abs_spin, abs_spin, abs_of_nonneg (hJ _ _), one_mul, mul_one]
    linarith [neg_abs_le (J p.1 p.2 * (spin (τ p.1) * spin (τ p.2))), hle p.1 p.2]

/-- The first inequality of Griffiths. -/
theorem griffiths_nonneg {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) {ι : Type}
    (s : Finset ι) (i : ι → V) : 0 ≤ meanW (isingWeight J 0) (fun σ => ∏ l ∈ s, spin (σ (i l))) := by
  unfold meanW
  refine div_nonneg ?_ (isingSum_pos J 0).le
  simp only [isingWeight_zero]
  exact Ferro.sum_nonneg (Ferro.mul (ferro_exp_sum _ _ _ _ fun q _ => div_nonneg (hJ _ _) two_pos.le)
    (Ferro.prod s _ fun l _ => ferro_spin _))

/-- The couplings of two mirror images `P` with bonds between the mirror images of the same site. -/
def mirrorJ {P : Type} [DecidableEq P] (J : P → P → ℝ) (b : P → ℝ) : P ⊕ P → P ⊕ P → ℝ
  | .inl x, .inl y => J x y
  | .inr x, .inr y => J x y
  | .inl x, .inr y => if x = y then b x else 0
  | .inr x, .inl y => if x = y then b x else 0

theorem mirror_weight {P : Type} [Fintype P] [DecidableEq P] (J : P → P → ℝ) (b : P → ℝ) (a τ : Row P) :
    isingWeight (mirrorJ J b) 0 (Sum.elim a (mulRow a τ)) = Real.exp (∑ x, b x * spin (τ x)) *
      Real.exp (∑ p : P × P, J p.1 p.2 / 2 * (1 + spin (τ p.1) * spin (τ p.2)) * (spin (a p.1) * spin (a p.2))) := by
  unfold isingWeight
  rw [← Real.exp_add, Fintype.sum_prod_type]
  congr 1
  simp only [Fintype.sum_sum_type, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mirrorJ, Sum.elim_inl,
    Sum.elim_inr, spin_mulRow, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h1 : ∀ x, b x * (spin (a x) * (spin (a x) * spin (τ x))) = b x * spin (τ x) := fun x => by
    linear_combination (b x * spin (τ x)) * spin_mul_spin_self (a x)
  have h2 : ∀ x, b x * (spin (a x) * spin (τ x) * spin (a x)) = b x * spin (τ x) := fun x => by
    linear_combination (b x * spin (τ x)) * spin_mul_spin_self (a x)
  simp only [h1, h2, Finset.sum_add_distrib]
  rw [show ∀ u v w z : ℝ, (u + v + (w + z)) / 2 = (v + w) / 2 + (u / 2 + z / 2) from fun u v w z => by ring]
  congr 1
  · ring
  · rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring

/-- **The mirror inequality** (Messager, Miracle-Solé): a spin is correlated more with a spin on its own side than with the mirror image. -/
theorem mirror_le {P : Type} [Fintype P] [DecidableEq P] (J : P → P → ℝ) (b : P → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (x y : P) :
    meanW (isingWeight (mirrorJ J b) 0) (fun σ => spin (σ (.inl y)) * spin (σ (.inr x))) ≤
      meanW (isingWeight (mirrorJ J b) 0) (fun σ => spin (σ (.inl y)) * spin (σ (.inl x))) := by
  unfold meanW
  refine div_le_div_of_nonneg_right ?_ (isingSum_pos _ 0).le
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  have key : ∑ σ : Row (P ⊕ P), (isingWeight (mirrorJ J b) 0 σ * (spin (σ (.inl y)) * spin (σ (.inl x))) -
      isingWeight (mirrorJ J b) 0 σ * (spin (σ (.inl y)) * spin (σ (.inr x)))) =
      ∑ τ : Row P, ((1 - spin (τ x)) * Real.exp (∑ x, b x * spin (τ x))) * ∑ a : Row P, (spin (a y) * spin (a x)) *
        Real.exp (∑ p : P × P, J p.1 p.2 / 2 * (1 + spin (τ p.1) * spin (τ p.2)) * (spin (a p.1) * spin (a p.2))) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv ⟨fun q => Sum.elim q.1 (mulRow q.1 q.2), fun σ => (fun x => σ (.inl x),
      mulRow (fun x => σ (.inl x)) fun x => σ (.inr x)), fun q => ?_, fun σ => ?_⟩ _ _ fun q => ?_
    · exact Prod.ext rfl ((mulRowEquiv q.1).left_inv q.2)
    · funext z
      rcases z with z | z
      · rfl
      · exact congrFun ((mulRowEquiv fun x => σ (.inl x)).left_inv fun x => σ (.inr x)) z
    · simp only [Equiv.coe_fn_mk, mirror_weight, Sum.elim_inl, Sum.elim_inr, spin_mulRow]
      ring
  rw [key]
  refine Finset.sum_nonneg fun τ _ => mul_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) ?_
  · linarith [(le_abs_self (spin (τ x))).trans (abs_spin (τ x)).le]
  · refine Ferro.sum_nonneg (((ferro_spin y).mul (ferro_spin x)).mul (ferro_exp_sum _ _ _ _ fun p _ => ?_))
    have h1 : |spin (τ p.1) * spin (τ p.2)| = 1 := by rw [abs_mul, abs_spin, abs_spin, one_mul]
    exact mul_nonneg (div_nonneg (hJ _ _) two_pos.le) (by linarith [neg_abs_le (spin (τ p.1) * spin (τ p.2))])

end ReadingsAux
end IsingCompleteness
