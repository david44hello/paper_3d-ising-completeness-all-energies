-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Graf2All

/-!
# `R` and the weights: smoothness, derivatives, convexity, bounds

The tools are in `Graf2Base` (noise and convolution), `Graf2Cut` (spreads of clusters), `Graf2Sym` (cut spreads), `Graf2Loc` (relevant partitions),
`Graf2Tr` (other names of the points) and `Graf2All` (all types of points).
-/

@[expose] public section
namespace IsingCompleteness.Graf
open scoped BigOperators InnerProductSpace
open MeasureTheory G2

attribute [local instance] pne lpr

/-- `R` and the weights are smooth where all energies are positive. -/
theorem R_smooth (θ : Noise) {ι : Type} [Fintype ι] [DecidableEq ι] (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : (ι → ℝ) × (ι → V2) => R θ ε σ x.1 x.2) {x | ∀ c, 0 < x.1 c} := by
 exact (csm θ ε σ (fun u : Finset ι → ℝ => ⨆ a : Part ι, lin ε σ a u) (lis _ fun a => lct ε σ a)).congr
  fun x _ => R_eq θ ε σ x.1 x.2 hε hσ

theorem weight_smooth (θ : Noise) {ι : Type} [Fintype ι] [DecidableEq ι] (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (a : Part ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : (ι → ℝ) × (ι → V2) => weight θ ε σ x.1 x.2 a) {x | ∀ c, 0 < x.1 c} := by
 exact (csm θ ε σ ((win (lin ε σ) a).indicator 1) (liw _ (fun b => lct ε σ b) a)).congr
  fun x _ => weq θ ε σ x.1 x.2 hε hσ a

/-- The derivatives of the weights in the energies and in the positions in units of `ε` have bounds that do not depend on `ε` and on the
distances of the points. -/
theorem weight_symbol (θ : Noise) (m₀ Y σ : ℝ) (hm : 0 < m₀) (hY : m₀ ≤ Y) (hσ : 0 < σ) (N : ℕ) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ε : ℝ) (E : ι → ℝ) (x : ι → V2) (a : Part ι), 0 < ε → Admissible m₀ Y E →
      ‖iteratedFDeriv ℝ N (fun z : (ι → ℝ) × (ι → V2) => weight θ ε σ z.1 (fun c => z.1 c • (x c + ε • z.2 c)) a) (E, 0)‖ ≤ C :=
 weight_all θ hm hσ N
/-- The same for `R` minus the value of the partition into single points, in units of `ε²`. -/
theorem R_symbol (θ : Noise) (m₀ Y σ : ℝ) (hm : 0 < m₀) (hY : m₀ ≤ Y) (hσ : 0 < σ) (N : ℕ) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ε : ℝ) (E : ι → ℝ) (x : ι → V2), 0 < ε → Admissible m₀ Y E →
      ‖iteratedFDeriv ℝ N (fun z : (ι → ℝ) × (ι → V2) => (ε ^ 2)⁻¹ * (R θ ε σ z.1 (fun c => z.1 c • (x c + ε • z.2 c)) -
        ∑ c, z.1 c * ‖x c + ε • z.2 c‖ ^ 2)) (E, 0)‖ ≤ C :=
 R_all θ hm hσ N

noncomputable section aux
open Finset
local notation "O" => (⊤ : ℕ∞)
private lemma touch (g : ℝ → ℝ) (D Q : ℝ) (hg : ContDiff ℝ O g) (h : ∀ s, g 0+(s*D+s^2/2*Q) ≤ g s) :
  HasDerivAt g D 0 ∧ Q ≤ iteratedDeriv 2 g 0 := by
 obtain ⟨h1, h2⟩ := contDiff_infty_iff_deriv.1 hg
 obtain ⟨h3, -⟩ := contDiff_infty_iff_deriv.1 h2
 obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun s => g s - (s*D+s^2/2*Q) := ⟨_, rfl⟩
 have hd : ∀ s, HasDerivAt F (deriv g s - (D+s*Q)) s := fun s => by
  rw [hF]; have h4 := (h1 s).hasDerivAt.sub (((hasDerivAt_id' s).mul_const D).add (((hasDerivAt_pow 2 s).div_const 2).mul_const Q))
  exact h4.congr_deriv (by first | ring1 | norm_num)
 have m1 : ∀ᶠ s in nhds (0 : ℝ), F 0 ≤ F s := Filter.Eventually.of_forall fun s => by
  have := h s
  rw [hF]; change g 0 - (0*D+0^2/2*Q) ≤ g s - (s*D+s^2/2*Q)
  linarith
 have hmin : IsLocalMin F 0 := m1
 have hD : deriv g 0 = D := by linarith [hmin.hasDerivAt_eq_zero (hd 0)]
 refine ⟨by rw [← hD]; exact (h1 0).hasDerivAt, ?_⟩
 have e : deriv F = fun s => deriv g s - (D+s*Q) := funext fun s => (hd s).deriv
 have h5 : HasDerivAt (fun s => deriv g s - (D+s*Q)) (deriv (deriv g) 0 - Q) 0 := by
  have h6 := (h3 0).hasDerivAt.sub (((hasDerivAt_id' (0 : ℝ)).mul_const Q).const_add D)
  exact h6.congr_deriv (by ring)
 have h7 : iteratedDeriv 2 g = deriv (deriv g) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
 by_contra hlt
 have neg : deriv (deriv F) 0 < 0 := by
  rw [e, h5.deriv]; rw [h7] at hlt
  linarith [not_le.1 hlt]
 have m2 : ∀ᶠ s in nhds (0 : ℝ), F s ≤ F 0 :=
  isLocalMax_of_deriv_deriv_neg neg hmin.deriv_eq_zero (hd 0).continuousAt
 have hc : F =ᶠ[nhds 0] fun _ => F 0 := by
  filter_upwards [m1, m2] with x a b using le_antisymm b a
 rw [hc.deriv.deriv_eq] at neg; simp at neg
private lemma hyp {J : Type} [Fintype J] (l : (J → ℝ) →ₗ[ℝ] ℝ) (w : J → ℝ) (hw : l w ≠ 0) (c : ℝ) :
  volume {h : J → ℝ | l h = c} = 0 := by
 rcases Set.eq_empty_or_nonempty {h : J → ℝ | l h = c} with h | ⟨p, hp⟩
 ·rw [h, measure_empty]
 ·refine measure_mono_null (t := (AffineSubspace.mk' p (LinearMap.ker l) : Set (J → ℝ))) (fun q hq => ?_)
   (Measure.addHaar_affineSubspace volume _ fun h => ?_)
  ·have h1 : l q = c := hq
   have h2 : l p = c := hp
   rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, h1, h2, sub_self]
  ·have h1 : w+p ∈ AffineSubspace.mk' p (LinearMap.ker l) := by rw [h]; simp
   rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_right, LinearMap.mem_ker] at h1; exact hw h1
variable {I : Type} [Fintype I] [DecidableEq I]
private lemma exd (a b : Part I) (hab : a ≠ b) : ∃ C, ¬ (C ∈ a.parts ↔ C ∈ b.parts) := by
 by_contra h
 exact hab (Finpartition.ext (Finset.ext fun C => not_not.1 fun h' => h ⟨C, h'⟩))
private def dl (a b : Part I) : (Finset I → ℝ) →ₗ[ℝ] ℝ where
 toFun h := ∑ C ∈ a.parts, h C - ∑ C ∈ b.parts, h C
 map_add' x y := by simp only [Pi.add_apply, sum_add_distrib]; ring
 map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]; ring
private lemma dl_ne (a b : Part I) (hab : a ≠ b) : ∃ w, dl a b w ≠ 0 := by
 obtain ⟨C, hC⟩ := exd a b hab
 refine ⟨fun D => if D = C then 1 else 0, ?_⟩
 by_cases h1 : C ∈ a.parts <;> by_cases h2 : C ∈ b.parts <;> simp_all [dl]
variable (T : Noise) (P S : ℝ) (E : I → ℝ) (k Z : I → V2)
local notation "N" => @nz I _ _ P S E k
local notation "M" => @pm T (Finset I) _
local notation "W" => weight T P S E k
private lemma nti (hP : 0 < P) (hS : 0 < S) : ∀ᵐ h ∂M, ∃ a, h ∈ win N a := by
 have h1 : ∀ a b : Part I, a ≠ b → ∀ᵐ h ∂M, N a h ≠ N b h := by
  intro a b hab
  obtain ⟨w, hw⟩ := dl_ne a b hab
  have hq : 0 < S*P^2 := mul_pos hS (pow_pos hP 2)
  have hv := hyp (dl a b) w hw ((val P E k b - val P E k a)/(S*P^2))
  have hac : M ≪ volume := by
   rw [pil T (Finset I)]; exact withDensity_absolutelyContinuous _ _
  refine ae_iff.2 (measure_mono_null (fun h hh => ?_) (hac hv))
  have he : N a h = N b h := not_not.1 hh
  change ∑ C ∈ a.parts, h C - ∑ C ∈ b.parts, h C = (val P E k b - val P E k a)/(S*P^2)
  rw [eq_div_iff hq.ne']; unfold nz noisy at he
  linarith
 have h2 := ae_all_iff.2 fun a : Part I => ae_all_iff.2 fun b : Part I => ae_all_iff.2 (h1 a b)
 filter_upwards [h2] with h hh
 obtain ⟨a, -, ha⟩ := seq fun a : Part I => N a h
 exact ⟨a, fun b hb => lt_of_le_of_ne (ha b) (hh b a hb)⟩
private lemma isu : Integrable (fun h => ⨆ a : Part I, N a h) M := by
 refine Integrable.of_bound (Measurable.iSup fun a => (nzc P S E k a).measurable).aestronglyMeasurable
  (∑ a : Part I, (|val P E k a| + |S*P^2| * (a.parts.card : ℝ))) ?_
 filter_upwards [aes T (Finset I)] with h hh
 refine (sab fun a : Part I => N a h).trans (sum_le_sum fun a _ => ?_)
 refine (abs_add_le (val P E k a) (S*P^2*∑ C ∈ a.parts, h C)).trans (add_le_add le_rfl ?_)
 rw [abs_mul]; refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
 have := sum_le_card_nsmul a.parts (fun C => |h C|) 1 (fun C _ => (hh C).le)
 simpa using this
private def dv (a : Part I) : ℝ :=
 ∑ C ∈ a.parts, 2*⟪∑ c ∈ C, k c, ∑ c ∈ C, Z c⟫_ℝ/∑ c ∈ C, E c
private def qv (a : Part I) : ℝ := ∑ C ∈ a.parts, 2*‖∑ c ∈ C, Z c‖^2/∑ c ∈ C, E c
private lemma pln (s : ℝ) (C : Finset I) : part E (k+s • Z) C =
  part E k C+s*(2*⟪∑ c ∈ C, k c, ∑ c ∈ C, Z c⟫_ℝ/∑ c ∈ C, E c) +
   s^2/2*(2*‖∑ c ∈ C, Z c‖^2/∑ c ∈ C, E c) := by
 have h : ∑ c ∈ C, (k+s • Z) c = ∑ c ∈ C, k c+s • ∑ c ∈ C, Z c := by
  simp only [Pi.add_apply, Pi.smul_apply, sum_add_distrib, smul_sum]
 unfold part
 rw [h, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
private lemma nzl (s : ℝ) (h : Finset I → ℝ) (a : Part I) :
  nz P S E (k+s • Z) a h = N a h+(s*dv E k Z a+s^2/2*qv E Z a) := by
 simp only [nz, noisy, val, dv, qv, pln, sum_add_distrib, ← mul_sum]
 ring
private lemma mai (hP : 0 < P) (hS : 0 < S) (s : ℝ) :
  R T P S E k+(s*∑ a, W a*dv E k Z a+s^2/2*∑ a, W a*qv E Z a) ≤
   R T P S E (k+s • Z) := by
 obtain ⟨t, ht⟩ : ∃ t : Part I → ℝ, ∀ a, t a = s*dv E k Z a+s^2/2*qv E Z a := ⟨_, fun _ => rfl⟩
 have i1 : ∀ a ∈ (univ : Finset (Part I)), Integrable ((win N a).indicator fun _ => t a)
   M := fun a _ => (integrable_const (t a)).indicator (nzm P S E k a)
 have hM : ∫ h, ∑ a, (win N a).indicator (fun _ => t a) h ∂M =
   s*∑ a, W a*dv E k Z a+s^2/2*∑ a, W a*qv E Z a := by
  rw [integral_finsetSum _ i1, mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun a _ => ?_
  rw [integral_indicator_const _ (nzm P S E k a), smul_eq_mul, ht]; change W a * _ = _
  ring
 have i0 := isu T P S E k
 have i2 := integrable_finsetSum _ i1
 rw [← hM]; refine (integral_add i0 i2).symm.le.trans (integral_mono_ae (i0.add i2) (isu T P S E (k+s • Z)) ?_)
 filter_upwards [nti T P S E k hP hS] with h hh
 obtain ⟨a, ha⟩ := hh
 have hb' : ∀ b, b ≠ a → N b h < N a h := ha
 have e0 : ∀ b, b ≠ a → h ∉ win N b := fun b hb hW => by
  have hW' : ∀ c, c ≠ b → N c h < N b h := hW
  exact lt_asymm (hW' a hb.symm) (hb' b hb)
 have e1 : ∑ b, (win N b).indicator (fun _ => t b) h = t a := by
  rw [sum_eq_single a (fun b _ hb => Set.indicator_of_notMem (e0 b hb) _) fun h' => absurd (mem_univ a) h']; exact Set.indicator_of_mem ha _
 have e2 : (⨆ b : Part I, N b h) ≤ N a h := ciSup_le fun b =>
  (eq_or_ne b a).elim (fun hb => by rw [hb]) fun hb => (hb' b hb).le
 have e3 := le_ciSup (f := fun b : Part I => nz P S E (k+s • Z) b h) (Set.finite_range _).bddAbove a
 have e4 := nzl P S E k Z s h a
 rw [← ht] at e4; change (⨆ b : Part I, N b h)+∑ b, (win N b).indicator (fun _ => t b) h ≤
  ⨆ b : Part I, nz P S E (k+s • Z) b h
 rw [e1]; exact (add_le_add e2 le_rfl).trans (e4.symm.le.trans e3)
private lemma lcd (hP : 0 < P) (hS : 0 < S) (hE : ∀ c, 0 < E c) :
  ContDiff ℝ O fun s : ℝ => R T P S E (k+s • Z) := by
 have h0 : ∀ c, ContDiff ℝ O fun s : ℝ => k c+s • Z c := fun c =>
  contDiff_const.add (contDiff_id.smul contDiff_const)
 have h1 : ContDiff ℝ O fun s : ℝ => k+s • Z := contDiff_pi.2 h0
 have h2 : ContDiff ℝ O fun s : ℝ => (E, k+s • Z) := contDiff_const.prodMk h1
 have hm : Set.MapsTo (fun s : ℝ => (E, k+s • Z)) Set.univ {x : (I → ℝ) × (I → V2) | ∀ c, 0 < x.1 c} :=
  fun _ _ => hE
 have h3 := (R_smooth T P S hP hS).comp h2.contDiffOn hm
 exact contDiffOn_univ.1 h3
private lemma line (hP : 0 < P) (hS : 0 < S) (hE : ∀ c, 0 < E c) :
  HasDerivAt (fun s : ℝ => R T P S E (k+s • Z)) (∑ a, W a*dv E k Z a) 0 ∧
  ∑ a, W a*qv E Z a ≤ iteratedDeriv 2 (fun s : ℝ => R T P S E (k+s • Z)) 0 := by
 refine touch _ _ _ (lcd T P S E k Z hP hS hE) fun s => ?_
 have e : k+(0 : ℝ) • Z = k := by simp
 have e1 := congrArg (R T P S E) e
 have h := mai T P S E k Z hP hS s
 change R T P S E (k+(0 : ℝ) • Z) + _ ≤ _
 rw [e1]; exact h
end aux
section
variable (θ : Noise) {ι : Type} [Fintype ι] [DecidableEq ι]
/-- The first derivative of `R` in the direction `η` of `k`. -/
theorem R_deriv (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (E : ι → ℝ) (hE : ∀ c, 0 < E c) (k η : ι → V2) :
    HasDerivAt (fun s : ℝ => R θ ε σ E (k + s • η))
      (∑ a, weight θ ε σ E k a * ∑ C ∈ a.parts, 2 * ⟪∑ c ∈ C, k c, ∑ c ∈ C, η c⟫_ℝ / ∑ c ∈ C, E c) 0 := by
 exact (line θ ε σ E k η hε hσ hE).1
/-- The second derivative is at least the mean of the second derivatives of the values. -/
theorem R_deriv2 (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (E : ι → ℝ) (hE : ∀ c, 0 < E c) (k η : ι → V2) :
    ∑ a, weight θ ε σ E k a * ∑ C ∈ a.parts, 2 * ‖∑ c ∈ C, η c‖ ^ 2 / ∑ c ∈ C, E c ≤ iteratedDeriv 2 (fun s : ℝ => R θ ε σ E (k + s • η)) 0 := by
 exact (line θ ε σ E k η hε hσ hE).2
end
section aux
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
private lemma kpa (p q : Part I) {C D : Finset I} {z : I} (hC : C ∈ p.parts) (hC' : C ∉ q.parts)
  (hD : D ∈ q.parts) (h1 : z ∈ C) (h2 : z ∈ D) : D ∉ p.parts := fun h3 => by
 have e : C = D := p.eq_of_mem_parts hC h3 h1 h2
 exact hC' (by rw [e]; exact hD)
private lemma two (p q : Part I) {C D : Finset I} {y : I} (hC : C ∈ p.parts \ q.parts) (hD : D ∈ q.parts \ p.parts)
  (h1 : y ∉ C) (h2 : y ∈ D) : 1 < (p.parts \ q.parts).card := by
 have h3 : p.part y ∈ p.parts := p.part_mem.2 (mem_univ y)
 have h4 : y ∈ p.part y := p.mem_part (mem_univ y)
 obtain ⟨h5, h6⟩ := mem_sdiff.1 hD
 exact one_lt_card.2 ⟨C, hC, p.part y, mem_sdiff.2 ⟨h3, kpa q p h5 h6 h3 h2 h4⟩, fun h => h1 (by rw [h]; exact h4)⟩
private lemma thx (a b : Part I) {A : Finset I} (hA : A ∈ a.parts) (hA' : A ∉ b.parts) :
  3 ≤ (a.parts \ b.parts).card+(b.parts \ a.parts).card := by
 obtain ⟨x, hx⟩ := a.nonempty_of_mem_parts hA
 have hB : b.part x ∈ b.parts := b.part_mem.2 (mem_univ x)
 have c1 : A ∈ a.parts \ b.parts := mem_sdiff.2 ⟨hA, hA'⟩
 have c2 : b.part x ∈ b.parts \ a.parts :=
  mem_sdiff.2 ⟨hB, kpa a b hA hA' hB hx (b.mem_part (mem_univ x))⟩
 have hne : ¬ ∀ y, y ∈ A ↔ y ∈ b.part x := fun h => hA' (by rw [Finset.ext h]; exact hB)
 obtain ⟨y, hy⟩ := not_forall.1 hne
 have d1 := card_pos.2 ⟨A, c1⟩
 have d2 := card_pos.2 ⟨_, c2⟩
 by_cases hyA : y ∈ A
 ·have := two b a c2 c1 (fun h => hy ⟨fun _ => h, fun _ => hyA⟩) hyA
  omega
 ·have hyB : y ∈ b.part x := not_not.1 fun h => hy ⟨fun h' => absurd h' hyA, fun h' => absurd h' h⟩
  have := two a b c1 c2 hyA hyB
  omega
private lemma thd (a b : Part I) (hab : a ≠ b) : 3 ≤ (a.parts \ b.parts).card+(b.parts \ a.parts).card := by
 obtain ⟨C, hC⟩ := exd a b hab
 by_cases h1 : C ∈ a.parts
 ·exact thx a b h1 fun h2 => hC ⟨fun _ => h2, fun _ => h1⟩
 ·rw [add_comm]; exact thx b a (not_not.1 fun h2 => hC ⟨fun h => absurd h h1, fun h => absurd h h2⟩) h1
private lemma adv (a b : Part I) (hab : a ≠ b) (h : Finset I → ℝ) (h1 : ∀ C ∈ a.parts, 3/4 ≤ h C)
  (h2 : ∀ C, C ∉ a.parts → h C ≤ -(3/4)) : 2 < ∑ C ∈ a.parts, h C - ∑ C ∈ b.parts, h C := by
 have e : ∑ C ∈ a.parts \ b.parts, h C - ∑ C ∈ b.parts \ a.parts, h C = ∑ C ∈ a.parts, h C - ∑ C ∈ b.parts, h C :=
  sum_sdiff_sub_sum_sdiff
 have s1 := card_nsmul_le_sum (a.parts \ b.parts) h (3/4) fun C hC => h1 C (mem_sdiff.1 hC).1
 have s2 := sum_le_card_nsmul (b.parts \ a.parts) h (-(3/4)) fun C hC => h2 C (mem_sdiff.1 hC).2
 rw [nsmul_eq_mul] at s1 s2; have h3 : (3 : ℝ) ≤ ((a.parts \ b.parts).card : ℝ)+((b.parts \ a.parts).card : ℝ) := by
  exact_mod_cast thd a b hab
 rw [← e]; linarith
private lemma lpo (T : Noise) : ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ p ≤ (T.law (Set.Ioi (3/4))).toReal ∧
  p ≤ (T.law (Set.Iio (-(3/4)))).toReal := by
 have H : ∀ (s : Set ℝ) (x y : ℝ), x < y → -1 ≤ x → y ≤ 1 → Set.Ioo x y ⊆ s → 0 < (T.law s).toReal := by
  intro s x y hxy hx hy hs
  refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
  rw [Noise.law, withDensity_apply_eq_zero T.smooth.continuous.measurable.ennreal_ofReal] at h0; have h1 : Set.Ioo x y ⊆ {z | ENNReal.ofReal (T.den z) ≠ 0} ∩ s := fun z hz =>
   ⟨(ENNReal.ofReal_pos.2 ((T.pos z).2 (abs_lt.2 ⟨hx.trans_lt hz.1, hz.2.trans_le hy⟩))).ne', hs hz⟩
  have h2 := measure_mono_null h1 h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2; linarith
 have p1 := H (Set.Ioi (3/4)) (3/4) 1 (by norm_num) (by norm_num) le_rfl fun z hz => hz.1
 have p2 := H (Set.Iio (-(3/4))) (-1) (-(3/4)) (by norm_num) le_rfl (by norm_num) fun z hz => hz.2
 exact ⟨min 1 (min _ _), lt_min one_pos (lt_min p1 p2), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
  (min_le_right _ _).trans (min_le_right _ _)⟩
end aux
/-- With more noise every relevant partition has a weight that is bounded below. -/
theorem weight_lower (θ : Noise) (n₀ : ℕ) (σ σ' : ℝ) (hσ : 0 < σ) (h : (n₀ + 1) * σ ≤ σ') : ∃ c : ℝ, 0 < c ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ε : ℝ) (E : ι → ℝ) (k : ι → V2) (a : Part ι), Fintype.card ι ≤ n₀ → 0 < ε →
      Relevant ε σ E k a → c ≤ weight θ ε σ' E k a := by
 obtain ⟨p, hp, hp1, hpa, hpb⟩ := lpo θ
 refine ⟨p^(2^n₀), pow_pos hp _, ?_⟩
 intro ι _ _ ε E k a hn hε hr
 have hσ' : 0 < σ' := lt_of_lt_of_le (mul_pos (by positivity) hσ) h
 obtain ⟨B, hB⟩ : ∃ B : Finset ι → Set ℝ, ∀ C, B C = if C ∈ a.parts then Set.Ioi (3/4) else Set.Iio (-(3/4)) :=
  ⟨_, fun _ => rfl⟩
 have hsub : Set.univ.pi B ⊆ win (nz ε σ' E k) a := by
  refine fun u hu => (?_ : ∀ b, b ≠ a → nz ε σ' E k b u < nz ε σ' E k a u)
  intro b hb
  have hu' : ∀ C, u C ∈ B C := Set.mem_univ_pi.1 hu
  have g1 : ∀ C ∈ a.parts, 3/4 ≤ u C := fun C hC => by
   have := hu' C
   rw [hB, if_pos hC] at this; exact (Set.mem_Ioi.1 this).le
  have g2 : ∀ C, C ∉ a.parts → u C ≤ -(3/4) := fun C hC => by
   have := hu' C
   rw [hB, if_neg hC] at this; exact (Set.mem_Iio.1 this).le
  have g3 := adv a b hb.symm u g1 g2
  have hn' : (Fintype.card ι : ℝ) ≤ n₀ := by exact_mod_cast hn
  have g4 : ((Fintype.card ι : ℝ)+1)*σ ≤ σ' :=
   (mul_le_mul_of_nonneg_right (by linarith) hσ.le).trans h
  have g5 := mul_le_mul_of_nonneg_right g4 (sq_nonneg ε)
  have g6 := mul_pos (mul_pos hσ' (pow_pos hε 2)) (sub_pos.2 g3)
  have g7 := hr b
  change val ε E k b+σ'*ε^2*∑ C ∈ b.parts, u C < val ε E k a+σ'*ε^2*∑ C ∈ a.parts, u C
  nlinarith [g5, g6, g7]
 have hbox : (pm θ (Finset ι) (Set.univ.pi B)).toReal = ∏ C, (θ.law (B C)).toReal := by
  rw [Measure.pi_pi, ENNReal.toReal_prod]
 have h1 : p^(2^n₀) ≤ ∏ C : Finset ι, (θ.law (B C)).toReal := by
  have h2 : p^(2^n₀) ≤ ∏ _C : Finset ι, p := by
   rw [Finset.prod_const, Finset.card_univ, Fintype.card_finset]; exact pow_le_pow_of_le_one hp.le hp1 (Nat.pow_le_pow_right (by norm_num) hn)
  refine h2.trans (Finset.prod_le_prod₀ (fun _ _ => hp.le) fun C _ => ?_)
  rw [hB]; split_ifs <;> assumption
 refine h1.trans ?_
 rw [← hbox]; exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
/-- The convexity is strict in the directions that a relevant partition sees. -/
theorem R_strict (θ : Noise) (n₀ : ℕ) (Y σ σ' : ℝ) (hY : 0 < Y) (hσ : 0 < σ) (h : (n₀ + 1) * σ ≤ σ') : ∃ c : ℝ, 0 < c ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ε : ℝ) (E : ι → ℝ) (k η : ι → V2), Fintype.card ι ≤ n₀ → 0 < ε → (∀ c, 0 < E c) → ∑ c, E c ≤ Y →
      c * etaSq ε σ E k η ≤ iteratedDeriv 2 (fun s : ℝ => R θ ε σ' E (k + s • η)) 0 := by
 obtain ⟨c, hc, H⟩ := weight_lower θ n₀ σ σ' hσ h
 have hσ' : 0 < σ' := lt_of_lt_of_le (mul_pos (by positivity) hσ) h
 refine ⟨c*(2/Y), by positivity, ?_⟩
 intro ι _ _ ε E k η hn hε hE hEY
 refine le_trans ?_ (R_deriv2 θ ε σ' hε hσ' E hE k η)
 unfold etaSq
 rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
 have hterm : ∀ C ∈ a.parts, 0 < ∑ c ∈ C, E c := fun C hC =>
  Finset.sum_pos (fun c _ => hE c) (a.nonempty_of_mem_parts hC)
 have h0 : 0 ≤ ∑ C ∈ a.parts, 2*‖∑ c ∈ C, η c‖^2/∑ c ∈ C, E c :=
  Finset.sum_nonneg fun C hC => div_nonneg (by positivity) (hterm C hC).le
 have hw : 0 ≤ weight θ ε σ' E k a := ENNReal.toReal_nonneg
 split_ifs with hr
 ·have h1 : 2/Y*∑ C ∈ a.parts, ‖∑ c ∈ C, η c‖^2 ≤ ∑ C ∈ a.parts, 2*‖∑ c ∈ C, η c‖^2/∑ c ∈ C, E c := by
   rw [Finset.mul_sum]; refine Finset.sum_le_sum fun C hC => ?_
   have h2 : ∑ c ∈ C, E c ≤ Y :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) fun c _ _ => (hE c).le).trans hEY
   rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_left (by positivity) (hterm C hC) h2
  rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left h1 hc.le).trans (mul_le_mul_of_nonneg_right (H ι ε E k a hn hε hr) h0)
 ·rw [mul_zero]; exact mul_nonneg hw h0
/-- All derivatives of `R` and of the weights in the direction `η` are bounded by the powers of `|η|_A`. -/
theorem R_local (θ : Noise) (m₀ Y ε σ K : ℝ) (hm : 0 < m₀) (hY : m₀ ≤ Y) (hε : 0 < ε) (hσ : 0 < σ) (j : ℕ) (hj : 1 ≤ j) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : ι → ℝ) (k η : ι → V2), Admissible m₀ Y E → (∀ c, ‖k c‖ ≤ K) →
      |iteratedDeriv j (fun s : ℝ => R θ ε σ E (k + s • η)) 0| ≤ C * Real.sqrt (etaSq ε σ E k η) ^ j ∧
      ∀ a : Part ι, |iteratedDeriv j (fun s : ℝ => weight θ ε σ E (k + s • η) a) 0| ≤ C * Real.sqrt (etaSq ε σ E k η) ^ j :=
 loc_all θ hm hε hσ j
end IsingCompleteness.Graf
