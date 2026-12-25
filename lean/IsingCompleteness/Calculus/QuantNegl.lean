-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.QuantExpand
public import IsingCompleteness.Calculus.QuantProd

/-!
# Products of symbols with disjoint supports are negligible on averages

`G(a₁) ⋯ G(a_n) = G(a₁ + ⋯ + a_n) R(Φ(h a))` with a smooth map `Φ` that vanishes to second order. With Taylor's formula for averages the product of the operators of `n` symbols is a sum of operators whose symbols are products
of derivatives of the symbols, up to an error of any order.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology

section
variable {E V B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- `Φ` is smooth in a ball about the origin, `Φ 0 = 0`, and `D` is its derivative there. -/
def Germ (Φ : B → E) (D : B →L[ℝ] E) : Prop := (∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ Φ (ball 0 r)) ∧ Φ 0 = 0 ∧ HasFDerivAt Φ D 0

theorem Germ.small {Φ : B → E} {D : B →L[ℝ] E} (h : Germ Φ D) {ε : ℝ} (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball (0 : B) r, Φ x ∈ ball (0 : E) ε := by
  have : ∀ᶠ x in 𝓝 (0 : B), Φ x ∈ ball (0 : E) ε := by
    refine h.2.2.continuousAt.eventually_mem ?_
    rw [h.2.1]; exact ball_mem_nhds _ hε
  exact Metric.eventually_nhds_iff_ball.1 this

theorem Germ.comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : E → F} {Φ : B → E} {D' : E →L[ℝ] F} {D : B →L[ℝ] E} (h' : Germ Ψ D') (h : Germ Φ D) :
    Germ (Ψ ∘ Φ) (D'.comp D) := by
  obtain ⟨⟨r', hr', hs'⟩, h0', hd'⟩ := h'
  obtain ⟨r₁, hr₁, h1⟩ := h.small hr'
  obtain ⟨⟨r, hr, hs⟩, h0, hd⟩ := h
  refine ⟨⟨min r r₁, lt_min hr hr₁, hs'.comp (hs.mono (ball_subset_ball (min_le_left _ _))) fun x hx => h1 x (ball_subset_ball (min_le_right _ _) hx)⟩, ?_, ?_⟩
  · simp [h0, h0']
  · exact HasFDerivAt.comp (0 : B) (by rw [h0]; exact hd') hd

theorem Germ.prodMk {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : B → F} {Φ : B → E} {D' : B →L[ℝ] F} {D : B →L[ℝ] E} (h : Germ Φ D) (h' : Germ Ψ D') :
    Germ (fun x => (Φ x, Ψ x)) (D.prod D') := by
  obtain ⟨⟨r', hr', hs'⟩, h0', hd'⟩ := h'
  obtain ⟨⟨r, hr, hs⟩, h0, hd⟩ := h
  exact ⟨⟨min r r', lt_min hr hr', (hs.mono (ball_subset_ball (min_le_left _ _))).prodMk (hs'.mono (ball_subset_ball (min_le_right _ _)))⟩, by simp [h0, h0'], hd.prodMk hd'⟩

theorem Germ.linear (D : B →L[ℝ] E) : Germ (fun x => D x) D := ⟨⟨1, one_pos, D.contDiff.contDiffOn⟩, map_zero D, D.hasFDerivAt⟩

namespace LocGroup
variable (𝔾 : LocGroup E V)

theorem germ_mul : Germ 𝔾.mul (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) :=
  ⟨⟨𝔾.r, 𝔾.r_pos, 𝔾.mul_smooth⟩, 𝔾.mul_zero 0 𝔾.zero_mem, 𝔾.hasStrictFDerivAt_mul.hasFDerivAt⟩

theorem mul_inv_self {x : E} (hx : x ∈ ball (0 : E) 𝔾.r) : 𝔾.mul (𝔾.inv x, x) = 0 := by
  have := 𝔾.inv_mul x hx 0 𝔾.zero_mem
  rwa [𝔾.mul_zero x hx] at this

theorem germ_inv : Germ 𝔾.inv (-ContinuousLinearMap.id ℝ E) := by
  have hd : HasFDerivAt 𝔾.inv (fderiv ℝ 𝔾.inv 0) 0 := ((𝔾.inv_smooth.contDiffAt (ball_mem_nhds _ 𝔾.r_pos)).differentiableAt (by simp)).hasFDerivAt
  have hg : Germ 𝔾.inv (fderiv ℝ 𝔾.inv 0) := ⟨⟨𝔾.r, 𝔾.r_pos, 𝔾.inv_smooth⟩, 𝔾.inv_zero, hd⟩
  have h1 := (𝔾.germ_mul.comp (hg.prodMk (Germ.linear (ContinuousLinearMap.id ℝ E)))).2.2
  have h2 : HasFDerivAt (𝔾.mul ∘ fun x : E => (𝔾.inv x, (ContinuousLinearMap.id ℝ E) x)) (0 : E →L[ℝ] E) 0 := by
    refine (hasFDerivAt_const (𝕜 := ℝ) (0 : E) (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E) 𝔾.r_pos] with x hx using 𝔾.mul_inv_self hx
  have h3 := h1.unique h2
  have h4 : fderiv ℝ 𝔾.inv 0 = -ContinuousLinearMap.id ℝ E := by
    ext x
    have := DFunLike.congr_fun h3 x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, _root_.add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply,
      _root_.zero_apply] at this
    rw [eq_neg_of_add_eq_zero_left this]; simp
  rwa [h4] at hg

theorem germ_ex : Germ 𝔾.ex (fderiv ℝ 𝔾.ex 0) :=
  ⟨⟨𝔾.r, 𝔾.r_pos, 𝔾.ex_smooth⟩, 𝔾.ex_zero, ((𝔾.ex_smooth.contDiffAt (ball_mem_nhds _ 𝔾.r_pos)).differentiableAt (by simp)).hasFDerivAt⟩

/-- The sum of the entries. -/
noncomputable def sumL (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) : (Fin n → V) →L[ℝ] V := ∑ i, ContinuousLinearMap.proj i

theorem sumL_apply {n : ℕ} (a : Fin n → V) : sumL V n a = ∑ i, a i := by simp [sumL, ContinuousLinearMap.sum_apply]

/-- The coordinates of the product of the motions with the parameters `a₁, …, a_n`. -/
def pr : ∀ {n : ℕ}, (Fin n → V) → E
  | 0, _ => 0
  | _ + 1, a => 𝔾.mul (𝔾.ex (a 0), pr fun i => a i.succ)

theorem germ_pr (n : ℕ) : Germ (𝔾.pr (n := n)) ((fderiv ℝ 𝔾.ex 0).comp (sumL V n)) := by
  induction n with
  | zero =>
    refine ⟨⟨1, one_pos, contDiffOn_const⟩, rfl, ?_⟩
    have : (fderiv ℝ 𝔾.ex 0).comp (sumL V 0) = 0 := by ext x; simp [sumL_apply]
    rw [this]; exact hasFDerivAt_const _ _
  | succ n ih =>
    let tl : (Fin (n + 1) → V) →L[ℝ] (Fin n → V) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
    have h1 := 𝔾.germ_mul.comp ((𝔾.germ_ex.comp (Germ.linear (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => V) 0))).prodMk (ih.comp (Germ.linear tl)))
    convert h1 using 1
    · rfl
    · ext x
      simp [sumL_apply, tl, Fin.sum_univ_succ]

theorem Gpr_eq (n : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ (h : ℝ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (Γ : LocRep 𝔾 h X) (a : Fin n → V), h • a ∈ ball (0 : Fin n → V) r →
    Γ.Gpr a = Γ.R (𝔾.pr (h • a)) := by
  induction n with
  | zero => exact ⟨1, one_pos, fun h X _ _ Γ a _ => Γ.R_zero.symm⟩
  | succ n ih =>
    obtain ⟨r₁, hr₁, h1⟩ := ih
    obtain ⟨r₂, hr₂, h2⟩ := (𝔾.germ_pr n).small 𝔾.r_pos
    obtain ⟨r₃, hr₃, h3⟩ := 𝔾.germ_ex.small 𝔾.r_pos
    refine ⟨min (min r₁ r₂) (min r₃ 𝔾.r), by simp [hr₁, hr₂, hr₃, 𝔾.r_pos], fun h X _ _ Γ a ha => ?_⟩
    rw [mem_ball_zero_iff] at ha
    have ha0 : ‖h • a 0‖ < min (min r₁ r₂) (min r₃ 𝔾.r) := (norm_le_pi_norm (h • a) 0).trans_lt ha
    have ha1 : ‖h • (fun i : Fin n => a i.succ)‖ < min (min r₁ r₂) (min r₃ 𝔾.r) :=
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i : Fin n => norm_le_pi_norm (h • a) i.succ).trans_lt ha
    simp only [lt_min_iff] at ha0 ha1
    have e1 := h1 h X Γ (fun i : Fin n => a i.succ) (mem_ball_zero_iff.2 ha1.1.1)
    change Γ.G (a 0) * Γ.Gpr (fun i : Fin n => a i.succ) = Γ.R (𝔾.mul (𝔾.ex (h • a 0), 𝔾.pr (h • (fun i : Fin n => a i.succ))))
    rw [e1, Γ.G_eq (a 0) (mem_ball_zero_iff.2 ha0.2.2), Γ.R_mul _ (h3 _ (mem_ball_zero_iff.2 ha0.2.1)) _ (h2 _ (mem_ball_zero_iff.2 ha1.1.2))]

/-- The difference of `n` motions and the motion with the sum of the parameters. -/
noncomputable def dev {n : ℕ} (a : Fin n → V) : E := 𝔾.mul (𝔾.inv (𝔾.ex (sumL V n a)), 𝔾.pr a)

theorem germ_dev (n : ℕ) : Germ (𝔾.dev (n := n)) 0 := by
  have h1 := 𝔾.germ_mul.comp ((𝔾.germ_inv.comp (𝔾.germ_ex.comp (Germ.linear (sumL V n)))).prodMk (𝔾.germ_pr n))
  convert h1 using 1
  · rfl
  · ext x
    simp

/-- `G(a₁) ⋯ G(a_n) = G(a₁ + ⋯ + a_n) R(Φ(h a))`. -/
theorem Gpr_eq_dev (n : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ (h : ℝ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (Γ : LocRep 𝔾 h X) (a : Fin n → V), h • a ∈ ball (0 : Fin n → V) r →
    Γ.Gpr a = Γ.G (sumL V n a) * Γ.R (𝔾.dev (h • a)) := by
  obtain ⟨r₁, hr₁, h1⟩ := 𝔾.Gpr_eq n
  obtain ⟨r₂, hr₂, h2⟩ := (𝔾.germ_pr n).small 𝔾.r_pos
  obtain ⟨r₃, hr₃, h3⟩ := (𝔾.germ_ex.comp (Germ.linear (sumL V n))).small 𝔾.r_pos
  obtain ⟨r₄, hr₄, h4⟩ := (𝔾.germ_inv.comp (𝔾.germ_ex.comp (Germ.linear (sumL V n)))).small 𝔾.r_pos
  obtain ⟨r₅, hr₅, h5⟩ := (Germ.linear (sumL V n)).small 𝔾.r_pos
  refine ⟨min r₁ (min (min r₂ r₃) (min r₄ r₅)), by simp [hr₁, hr₂, hr₃, hr₄, hr₅], fun h X _ _ Γ a ha => ?_⟩
  rw [mem_ball_zero_iff] at ha
  simp only [lt_min_iff] at ha
  have m2 := h2 _ (mem_ball_zero_iff.2 ha.2.1.1)
  have m3 := h3 _ (mem_ball_zero_iff.2 ha.2.1.2)
  have m4 := h4 _ (mem_ball_zero_iff.2 ha.2.2.1)
  have m5 := h5 _ (mem_ball_zero_iff.2 ha.2.2.2)
  simp only [Function.comp_apply] at m3 m4 m5
  have e1 : Γ.G (sumL V n a) = Γ.R (𝔾.ex (sumL V n (h • a))) := by
    rw [Γ.G_eq (sumL V n a) (by rw [← map_smul]; exact m5), ← map_smul]
  have e2 : Γ.R (𝔾.ex (sumL V n (h • a))) * Γ.R (𝔾.inv (𝔾.ex (sumL V n (h • a)))) = 1 := by
    rw [← Γ.R_mul _ m3 _ m4]
    have := 𝔾.mul_inv _ m3 0 𝔾.zero_mem
    rw [𝔾.mul_zero _ m4] at this
    rw [this, Γ.R_zero]
  rw [e1, dev, Γ.R_mul _ m4 _ m2, ← mul_assoc, e2, one_mul, h1 h X Γ a (mem_ball_zero_iff.2 ha.1)]

end LocGroup

end

end IsingCompleteness.Quant
