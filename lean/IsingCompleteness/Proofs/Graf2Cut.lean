-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Tactic
public import IsingCompleteness.Defs.Graf

/-!
# Tools for `Graf2`: the spread of a cluster, cut off smoothly, has bounded derivatives

`ww C (E, ξ) = ∑_{c ∈ C} E c |ξ c - ξ_C|²` is the spread of the cluster `C`. It does not change if the points of `C` are moved together, so where
it is bounded the points can be moved into a fixed compact set; where it is large the function `cut M (ww C ·)` is constant.
-/

@[expose] public section
namespace IsingCompleteness.Graf.G2
open scoped BigOperators InnerProductSpace
open Finset

noncomputable section
local notation "O" => (⊤ : ℕ∞)

section spread
variable {I : Type}

/-- The spread of a cluster: `∑ E_c |ξ_c|² - |∑ E_c ξ_c|² / ∑ E_c`. -/
def ww (C : Finset I) (x : (I → ℝ) × (I → V2)) : ℝ :=
  ∑ c ∈ C, x.1 c * ‖x.2 c‖ ^ 2 - ‖∑ c ∈ C, x.1 c • x.2 c‖ ^ 2 / ∑ c ∈ C, x.1 c

lemma ww_shift (C : Finset I) (E : I → ℝ) (ξ b : I → V2) (v : V2) (hE : ∀ c, 0 < E c) (hb : ∀ c ∈ C, b c = v) :
    ww C (E, ξ + b) = ww C (E, ξ) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [ww]
  have he : 0 < ∑ c ∈ C, E c := sum_pos (fun c _ => hE c) hC
  have h1 : ∑ c ∈ C, E c • (ξ + b) c = ∑ c ∈ C, E c • ξ c + (∑ c ∈ C, E c) • v := by
    rw [sum_smul, ← sum_add_distrib]
    exact sum_congr rfl fun c hc => by rw [Pi.add_apply, hb c hc, smul_add]
  have h2 : ∑ c ∈ C, E c * ‖(ξ + b) c‖ ^ 2 =
      ∑ c ∈ C, E c * ‖ξ c‖ ^ 2 + 2 * ⟪∑ c ∈ C, E c • ξ c, v⟫_ℝ + (∑ c ∈ C, E c) * ‖v‖ ^ 2 := by
    rw [sum_inner, mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    rw [Pi.add_apply, hb c hc, norm_add_sq_real, real_inner_smul_left]
    ring
  change ∑ c ∈ C, E c * ‖(ξ + b) c‖ ^ 2 - ‖∑ c ∈ C, E c • (ξ + b) c‖ ^ 2 / ∑ c ∈ C, E c =
    ∑ c ∈ C, E c * ‖ξ c‖ ^ 2 - ‖∑ c ∈ C, E c • ξ c‖ ^ 2 / ∑ c ∈ C, E c
  rw [h1, h2, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- The spread around the centre of the cluster. -/
lemma ww_cen (C : Finset I) (E : I → ℝ) (ξ : I → V2) (hE : ∀ c, 0 < E c) :
    ww C (E, ξ) = ∑ c ∈ C, E c * ‖ξ c - (∑ c ∈ C, E c)⁻¹ • ∑ c ∈ C, E c • ξ c‖ ^ 2 := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [ww]
  have he : 0 < ∑ c ∈ C, E c := sum_pos (fun c _ => hE c) hC
  obtain ⟨u, hu⟩ : ∃ u, u = (∑ c ∈ C, E c)⁻¹ • ∑ c ∈ C, E c • ξ c := ⟨_, rfl⟩
  rw [← hu, ← ww_shift C E ξ (fun _ => -u) (-u) hE fun _ _ => rfl]
  have h1 : ∑ c ∈ C, E c • (ξ + fun _ : I => -u : I → V2) c = 0 := by
    have h2 : ∑ c ∈ C, E c • (ξ + fun _ : I => -u : I → V2) c = ∑ c ∈ C, E c • ξ c - (∑ c ∈ C, E c) • u := by
      rw [sum_smul, ← sum_sub_distrib]
      exact sum_congr rfl fun c _ => by rw [Pi.add_apply, smul_add, smul_neg, sub_eq_add_neg]
    rw [h2, hu, smul_smul, mul_inv_cancel₀ he.ne', one_smul, sub_self]
  change ∑ c ∈ C, E c * ‖(ξ + fun _ : I => -u : I → V2) c‖ ^ 2 - ‖∑ c ∈ C, E c • (ξ + fun _ : I => -u : I → V2) c‖ ^ 2 / ∑ c ∈ C, E c = _
  rw [h1, norm_zero]
  simp [sub_eq_add_neg]

lemma ww_nonneg (C : Finset I) (E : I → ℝ) (ξ : I → V2) (hE : ∀ c, 0 < E c) : 0 ≤ ww C (E, ξ) := by
  rw [ww_cen C E ξ hE]
  exact sum_nonneg fun c _ => mul_nonneg (hE c).le (sq_nonneg _)

lemma ww_single (c : I) (E : I → ℝ) (ξ : I → V2) (hE : ∀ c, 0 < E c) : ww {c} (E, ξ) = 0 := by
  rw [ww_cen _ E ξ hE]
  simp [smul_smul, inv_mul_cancel₀ (hE c).ne']

lemma ww_empty (x : (I → ℝ) × (I → V2)) : ww ∅ x = 0 := by simp [ww]

/-- The points of a cluster can be moved together so that their distance from the origin is bounded by the spread. -/
lemma norml {m : ℝ} (hm : 0 < m) (C : Finset I) (E : I → ℝ) (ξ : I → V2) (hE : ∀ c, m ≤ E c) :
    ∃ b : I → V2, (∃ v, ∀ c ∈ C, b c = v) ∧ ∀ c, m * ‖(ξ + b) c‖ ^ 2 ≤ ww C (E, ξ) := by
  classical
  have hE0 : ∀ c, 0 < E c := fun c => hm.trans_le (hE c)
  obtain ⟨u, hu⟩ : ∃ u, u = (∑ c ∈ C, E c)⁻¹ • ∑ c ∈ C, E c • ξ c := ⟨_, rfl⟩
  refine ⟨fun c => if c ∈ C then -u else -ξ c, ⟨-u, fun c hc => by simp [hc]⟩, fun c => ?_⟩
  by_cases hc : c ∈ C
  · rw [ww_cen C E ξ hE0, ← hu]
    have h1 := single_le_sum (f := fun c => E c * ‖ξ c - u‖ ^ 2)
      (fun c _ => mul_nonneg (hE0 c).le (sq_nonneg _)) hc
    refine le_trans ?_ h1
    have h2 : (ξ + fun c => if c ∈ C then -u else -ξ c) c = ξ c - u := by simp [hc, sub_eq_add_neg]
    rw [h2]
    exact mul_le_mul_of_nonneg_right (hE c) (sq_nonneg _)
  · have h2 : (ξ + fun c => if c ∈ C then -u else -ξ c) c = 0 := by simp [hc]
    rw [h2, norm_zero]
    simpa using ww_nonneg C E ξ hE0

variable [Fintype I]

/-- The set of positive energies. -/
def posE (I : Type) : Set ((I → ℝ) × (I → V2)) := {x | ∀ c, 0 < x.1 c}

omit [Fintype I] in
lemma mem_posE {x : (I → ℝ) × (I → V2)} : x ∈ posE I ↔ ∀ c, 0 < x.1 c := Iff.rfl

lemma posE_open : IsOpen (posE I) := by
  have e : posE I = ⋂ c, {x | 0 < x.1 c} := by ext x; simp [posE]
  rw [e]
  exact isOpen_iInter_of_finite fun c => isOpen_lt continuous_const ((continuous_apply c).comp continuous_fst)

lemma ww_sm (C : Finset I) : ContDiffOn ℝ O (ww C) (posE I) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun x _ => ww_empty x
  have e1 : ∀ c, ContDiff ℝ O (fun x : (I → ℝ) × (I → V2) => x.1 c) := fun c =>
    (contDiff_apply ℝ (fun _ : I => ℝ) c).comp contDiff_fst
  have e2 : ∀ c, ContDiff ℝ O (fun x : (I → ℝ) × (I → V2) => x.2 c) := fun c =>
    (contDiff_apply ℝ (fun _ : I => V2) c).comp contDiff_snd
  have h1 : ContDiff ℝ O (fun x : (I → ℝ) × (I → V2) => ∑ c ∈ C, x.1 c * ‖x.2 c‖ ^ 2) :=
    ContDiff.sum fun c _ => (e1 c).mul ((e2 c).norm_sq ℝ)
  have h2 : ContDiff ℝ O (fun x : (I → ℝ) × (I → V2) => ∑ c ∈ C, x.1 c • x.2 c) :=
    ContDiff.sum fun c _ => (e1 c).smul (e2 c)
  have h3 : ContDiff ℝ O (fun x : (I → ℝ) × (I → V2) => ∑ c ∈ C, x.1 c) := ContDiff.sum fun c _ => e1 c
  exact h1.contDiffOn.sub ((h2.norm_sq ℝ).contDiffOn.div h3.contDiffOn fun x hx =>
    (sum_pos (fun c _ => mem_posE.1 hx c) hC).ne')
end spread

section cutoff

/-- `cut M w = w` for `w ≤ M` and `cut M w = M` for `w ≥ M + 1`. -/
def cut (M w : ℝ) : ℝ := w + Real.smoothTransition (w - M) * (M - w)

lemma cut_lo {M w : ℝ} (h : w ≤ M) : cut M w = w := by
  rw [cut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

lemma cut_hi {M w : ℝ} (h : M + 1 ≤ w) : cut M w = M := by
  rw [cut, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  ring

lemma cut_ge {M w : ℝ} (h : M ≤ w) : M ≤ cut M w := by
  have h1 := Real.smoothTransition.le_one (w - M)
  have h2 := Real.smoothTransition.nonneg (w - M)
  unfold cut
  nlinarith

lemma cut_nonneg {M w : ℝ} (hM : 0 ≤ M) (hw : 0 ≤ w) : 0 ≤ cut M w := by
  rcases le_total w M with h | h
  · rwa [cut_lo h]
  · exact hM.trans (cut_ge h)

lemma cut_sm (M : ℝ) : ContDiff ℝ O (cut M) := by
  unfold cut
  exact contDiff_id.add ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub contDiff_id))
end cutoff

section bounds
variable {I : Type} [Fintype I]

/-- A smooth function on an open set has continuous derivatives there, so they are bounded on compact sets. -/
lemma bdd_of_compact {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} {U K : Set V} (hU : IsOpen U) (hf : ContDiffOn ℝ O f U) (hK : IsCompact K) (hKU : K ⊆ U) (i : ℕ) :
    ∃ D : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ D := by
  refine hK.exists_bound_of_continuousOn fun x hx => ?_
  have h1 : ContDiffAt ℝ O f x := hf.contDiffAt (hU.mem_nhds (hKU hx))
  have h2 : ContDiffAt ℝ 0 (iteratedFDeriv ℝ i f) x := h1.iteratedFDeriv_right (by
    rw [zero_add]
    exact_mod_cast le_top)
  exact h2.continuousAt.continuousWithinAt

/-- Energies in `[m, Y]`. -/
def box (m Y : ℝ) (x : (I → ℝ) × (I → V2)) : Prop := ∀ c, m ≤ x.1 c ∧ x.1 c ≤ Y

lemma cut_ww_sm (M : ℝ) (C : Finset I) : ContDiffOn ℝ O (fun x => cut M (ww C x)) (posE I) :=
  (cut_sm M).comp_contDiffOn (ww_sm C)

lemma der_cut {m : ℝ} (hm : 0 < m) (Y M : ℝ) (C : Finset I) (i : ℕ) : ∃ D : ℝ, ∀ x, box m Y x →
    ‖iteratedFDeriv ℝ i (fun x : (I → ℝ) × (I → V2) => cut M (ww C x)) x‖ ≤ D := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt ((M + 1) / m) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Set ((I → ℝ) × (I → V2)),
    K = (Set.univ.pi fun _ : I => Set.Icc m Y) ×ˢ Metric.closedBall 0 r := ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [hK]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_closedBall 0 r)
  have hKU : K ⊆ posE I := by
    intro x hx c
    rw [hK] at hx
    exact hm.trans_le (Set.mem_univ_pi.1 hx.1 c).1
  obtain ⟨D, hD⟩ := bdd_of_compact posE_open (cut_ww_sm M C) hKc hKU i
  refine ⟨max D ‖iteratedFDeriv ℝ i (fun _ : (I → ℝ) × (I → V2) => M) 0‖, fun x hx => ?_⟩
  have hxU : x ∈ posE I := fun c => hm.trans_le (hx c).1
  have hnh := posE_open.mem_nhds hxU
  rcases le_or_gt (ww C x) (M + 1) with h | h
  · obtain ⟨b, ⟨v, hv⟩, hb⟩ := norml hm C x.1 x.2 fun c => (hx c).1
    have e1 : (fun z : (I → ℝ) × (I → V2) => cut M (ww C z)) =ᶠ[nhds x]
        fun z => cut M (ww C (z + ((0 : I → ℝ), b))) := by
      filter_upwards [hnh] with z hz
      have e2 : z + ((0 : I → ℝ), b) = (z.1, z.2 + b) := by ext <;> simp
      rw [e2, ww_shift C z.1 z.2 b v hz hv]
    rw [(e1.iteratedFDeriv ℝ i).eq_of_nhds,
      iteratedFDeriv_comp_add_right (f := fun z : (I → ℝ) × (I → V2) => cut M (ww C z)) i ((0 : I → ℝ), b) x]
    refine (hD _ ?_).trans (le_max_left _ _)
    have e2 : x + ((0 : I → ℝ), b) = (x.1, x.2 + b) := by ext <;> simp
    rw [e2, hK]
    refine ⟨Set.mem_univ_pi.2 fun c => ⟨(hx c).1, (hx c).2⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by rw [hr]; exact Real.sqrt_nonneg _)).2 fun c => ?_
    rw [hr]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hm, mul_comm]
    exact (hb c).trans h
  · have hc : ContinuousAt (ww C) x := ((ww_sm C).contDiffAt hnh).continuousAt
    have e1 : (fun z : (I → ℝ) × (I → V2) => cut M (ww C z)) =ᶠ[nhds x] fun _ => M := by
      filter_upwards [hc.eventually (lt_mem_nhds h)] with z hz
      exact cut_hi (le_of_lt hz)
    rw [(e1.iteratedFDeriv ℝ i).eq_of_nhds]
    have e2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun _ : (I → ℝ) × (I → V2) => M) i x 0
    rw [zero_add] at e2
    rw [← e2]
    exact le_max_right _ _

/-- All cut spreads together, in the units of the noise. -/
def cs (M σ : ℝ) (x : (I → ℝ) × (I → V2)) (C : Finset I) : ℝ := -(cut M (ww C x) / σ)

lemma cs_sm (M σ : ℝ) : ContDiffOn ℝ O (cs (I := I) M σ) (posE I) :=
  contDiffOn_pi.2 fun C => ((cut_ww_sm M C).div_const σ).neg

lemma der_cs {m : ℝ} (hm : 0 < m) (Y M σ : ℝ) (i : ℕ) : ∃ D : ℝ, ∀ x, box m Y x →
    ‖iteratedFDeriv ℝ i (cs (I := I) M σ) x‖ ≤ D := by
  classical
  choose D hD using fun C : Finset I => der_cut hm Y M C i
  obtain ⟨L, hL⟩ : ∃ L : Finset I → ℝ →L[ℝ] (Finset I → ℝ), ∀ C, L C =
    ContinuousLinearMap.toSpanSingleton ℝ (Pi.single C (-(1 / σ))) := ⟨_, fun _ => rfl⟩
  have e : cs (I := I) M σ = fun x => ∑ C, (L C ∘ fun x => cut M (ww C x)) x := by
    funext x C
    rw [Finset.sum_apply, sum_eq_single C]
    · simp [hL, cs, div_eq_mul_inv]
    · intro B _ hB
      simp [hL, hB.symm]
    · exact fun h => absurd (mem_univ C) h
  refine ⟨∑ C, ‖L C‖ * D C, fun x hx => ?_⟩
  have hxU : x ∈ posE I := fun c => hm.trans_le (hx c).1
  have hs : ∀ C : Finset I, ContDiffAt ℝ O (fun x => cut M (ww C x)) x := fun C =>
    (cut_ww_sm M C).contDiffAt (posE_open.mem_nhds hxU)
  have hi : (i : WithTop ℕ∞) ≤ O := by exact_mod_cast le_top
  rw [e, iteratedFDeriv_fun_sum_apply fun C _ => ((L C).contDiff.contDiffAt.comp x (hs C)).of_le hi]
  refine (norm_sum_le _ _).trans (sum_le_sum fun C _ => ?_)
  exact ((L C).norm_iteratedFDeriv_comp_left (hs C) hi).trans
    (mul_le_mul_of_nonneg_left (hD C x hx) (norm_nonneg _))

/-- A smooth function of the cut spreads has derivatives that are bounded for all positions of the points. -/
lemma der_comp {m : ℝ} (hm : 0 < m) (Y M σ : ℝ) (G : (Finset I → ℝ) → ℝ) (hG : ContDiff ℝ O G) (n : ℕ) :
    ∃ D : ℝ, ∀ x, box m Y x → ‖iteratedFDeriv ℝ n (fun x => G (cs (I := I) M σ x)) x‖ ≤ D := by
  choose D hD using fun i : ℕ => der_cs (I := I) hm Y M σ i
  have hb : ∀ i : ℕ, ∃ A : ℝ, ∀ u ∈ Metric.closedBall (0 : Finset I → ℝ) (D 0), ‖iteratedFDeriv ℝ i G u‖ ≤ A :=
    fun i => bdd_of_compact isOpen_univ hG.contDiffOn (isCompact_closedBall _ _) (Set.subset_univ _) i
  choose A hA using hb
  obtain ⟨A', hA'⟩ : ∃ A', A' = ∑ i ∈ range (n + 1), |A i| := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = 1 + ∑ i ∈ range (n + 1), |D i| := ⟨_, rfl⟩
  refine ⟨n.factorial * A' * D' ^ n, fun x hx => ?_⟩
  have hxU : x ∈ posE I := fun c => hm.trans_le (hx c).1
  have hi : (n : WithTop ℕ∞) ≤ O := by exact_mod_cast le_top
  have h1 : (1 : ℝ) ≤ D' := by
    rw [hD']
    have := sum_nonneg fun i (_ : i ∈ range (n + 1)) => abs_nonneg (D i)
    linarith
  have h0 : cs M σ x ∈ Metric.closedBall (0 : Finset I → ℝ) (D 0) := by
    rw [mem_closedBall_zero_iff, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := cs (I := I) M σ)]
    exact hD 0 x hx
  rw [← iteratedFDerivWithin_of_isOpen n posE_open hxU]
  refine norm_iteratedFDerivWithin_comp_le (N := O) (t := Set.univ) (g := G) (f := cs (I := I) M σ) hG.contDiffOn
    (cs_sm M σ) hi uniqueDiffOn_univ posE_open.uniqueDiffOn (Set.mapsTo_univ _ _) hxU (fun i hin => ?_) fun i h1i hin => ?_
  · rw [iteratedFDerivWithin_univ, hA']
    exact (hA i _ h0).trans ((le_abs_self _).trans
      (single_le_sum (f := fun i => |A i|) (fun i _ => abs_nonneg _) (mem_range.2 (Nat.lt_succ_of_le hin))))
  · rw [iteratedFDerivWithin_of_isOpen i posE_open hxU]
    have h2 : D i ≤ D' := by
      rw [hD']
      have h3 := single_le_sum (f := fun i => |D i|) (fun i _ => abs_nonneg _) (mem_range.2 (Nat.lt_succ_of_le hin))
      have h4 := le_abs_self (D i)
      linarith
    exact ((hD i x hx).trans h2).trans (le_self_pow₀ h1 (by omega))
end bounds
end
end IsingCompleteness.Graf.G2
