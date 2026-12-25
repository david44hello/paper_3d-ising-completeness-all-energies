-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Graf2Cut
public import IsingCompleteness.Proofs.Graf2Tr

/-!
# Tools for `Graf2`: near a configuration only the relevant partitions count

For a set `A` of partitions, `R` and the weights near `(E, k)` are smooth functions of the energies and of the vectors `k_C` of the clusters of the
partitions in `A`, if `A` contains the relevant partitions. So the derivatives in the direction `η` only see the vectors `η_C` of these clusters.
-/

@[expose] public section
namespace IsingCompleteness.Graf.G2
open scoped BigOperators InnerProductSpace
open MeasureTheory Finset
attribute [local instance] pne lpr

noncomputable section
local notation "O" => (⊤ : ℕ∞)

/-- The derivatives along a line are bounded by the derivatives of the function. -/
lemma line_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V → ℝ} {U : Set V} (hU : IsOpen U)
    (hF : ContDiffOn ℝ O F U) {x : V} (hx : x ∈ U) (v : V) (j : ℕ) :
    |iteratedDeriv j (fun s : ℝ => F (x + s • v)) 0| ≤ ‖iteratedFDeriv ℝ j F x‖ * ‖v‖ ^ j := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] V, L = ContinuousLinearMap.toSpanSingleton ℝ v := ⟨_, rfl⟩
  have hLs : ∀ s, L s = s • v := fun s => by rw [hL]; rfl
  have hLn : ‖L‖ = ‖v‖ := by rw [hL, ContinuousLinearMap.norm_toSpanSingleton]
  obtain ⟨U', hU'⟩ : ∃ U' : Set V, U' = (fun z => x + z) ⁻¹' U := ⟨_, rfl⟩
  have hUo : IsOpen U' := by rw [hU']; exact hU.preimage (continuous_const.add continuous_id)
  have hF' : ContDiffOn ℝ O (fun z => F (x + z)) U' := by
    rw [hU']
    exact hF.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz
  have h0 : L 0 ∈ U' := by
    rw [hU', map_zero]
    change x + 0 ∈ U
    rwa [add_zero]
  have hV : IsOpen (L ⁻¹' U') := hUo.preimage L.continuous
  have hj : (j : WithTop ℕ∞) ≤ O := by exact_mod_cast le_top
  have key := L.iteratedFDerivWithin_comp_right hF' hUo.uniqueDiffOn hV.uniqueDiffOn h0 hj
  rw [iteratedFDerivWithin_of_isOpen j hV h0, iteratedFDerivWithin_of_isOpen j hUo h0, map_zero,
    iteratedFDeriv_comp_add_left, add_zero] at key
  have e : (fun s : ℝ => F (x + s • v)) = (fun z => F (x + z)) ∘ L := funext fun s => by
    rw [Function.comp_apply, hLs]
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, e, key]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin, hLn]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The shift of the noise as a function of the energies and of the vectors of the clusters. -/
def sp (P S : ℝ) (x : (I → ℝ) × (Finset I → V2)) (C : Finset I) : ℝ := ‖x.2 C‖ ^ 2 / (∑ c ∈ C, x.1 c) / (S * P ^ 2)

/-- Positive energies. -/
def posF (I : Type) : Set ((I → ℝ) × (Finset I → V2)) := {x | ∀ c, 0 < x.1 c}

omit [DecidableEq I] in
lemma posF_open : IsOpen (posF I) := by
  have e : posF I = ⋂ c, {x | 0 < x.1 c} := by ext x; simp [posF]
  rw [e]
  exact isOpen_iInter_of_finite fun c => isOpen_lt continuous_const ((continuous_apply c).comp continuous_fst)

omit [DecidableEq I] in
lemma sp_sm (P S : ℝ) : ContDiffOn ℝ O (sp (I := I) P S) (posF I) := by
  refine contDiffOn_pi.2 fun C => ?_
  change ContDiffOn ℝ O (fun x : (I → ℝ) × (Finset I → V2) => ‖x.2 C‖ ^ 2 / (∑ c ∈ C, x.1 c) / (S * P ^ 2)) _
  rcases C.eq_empty_or_nonempty with rfl | hC
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun x _ => by simp
  have h1 : ContDiff ℝ O (fun x : (I → ℝ) × (Finset I → V2) => x.2 C) :=
    (contDiff_apply ℝ (fun _ : Finset I => V2) C).comp contDiff_snd
  have h2 : ContDiff ℝ O (fun x : (I → ℝ) × (Finset I → V2) => ∑ c ∈ C, x.1 c) :=
    ContDiff.sum fun c _ => (contDiff_apply ℝ (fun _ : I => ℝ) c).comp contDiff_fst
  have h3 : ∀ x ∈ posF I, ∑ c ∈ C, x.1 c ≠ 0 := fun x hx => by
    have hx' : ∀ c, 0 < x.1 c := hx
    exact (sum_pos (fun c _ => hx' c) hC).ne'
  exact ((h1.norm_sq ℝ).contDiffOn.div h2.contDiffOn h3).div_const _

open Classical in
/-- The vectors of the clusters of the partitions in `A`; the other ones are replaced by zero. -/
def pk (A : Finset (Part I)) (k : I → V2) (C : Finset I) : V2 := if ∃ a ∈ A, C ∈ a.parts then ∑ c ∈ C, k c else 0

lemma pk_line (A : Finset (Part I)) (k η : I → V2) (s : ℝ) : pk A (k + s • η) = pk A k + s • pk A η := by
  funext C
  simp only [pk, Pi.add_apply, Pi.smul_apply]
  split_ifs
  · rw [sum_add_distrib, smul_sum]
  · simp

lemma pk_of {A : Finset (Part I)} {a : Part I} (ha : a ∈ A) {C : Finset I} (hC : C ∈ a.parts) (k : I → V2) :
    pk A k C = ∑ c ∈ C, k c := by
  unfold pk
  rw [ite_eq_left ⟨a, ha, hC⟩]

lemma pk_norm (A : Finset (Part I)) {k : I → V2} {K : ℝ} (hk : ∀ c, ‖k c‖ ≤ K) (C : Finset I) :
    ‖pk A k C‖ ≤ Fintype.card I * |K| := by
  have h0 : (0 : ℝ) ≤ Fintype.card I * |K| := by positivity
  unfold pk
  split_ifs
  · have h1 : ‖∑ c ∈ C, k c‖ ≤ ∑ c ∈ C, |K| := norm_sum_le_of_le _ fun c _ => (hk c).trans (le_abs_self K)
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : (C.card : ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ C
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg K))
  · rwa [norm_zero]

/-- The bound for one function of the noise. -/
lemma loc_bound (T : Noise) (F : (Finset I → ℝ) → ℝ) (hF : LocallyIntegrable F volume) {m : ℝ} (hm : 0 < m) (Y P S K : ℝ) (j : ℕ)
    (A : Finset (Part I)) : ∃ D : ℝ, ∀ (E : I → ℝ) (k η : I → V2), Admissible m Y E → (∀ c, ‖k c‖ ≤ K) →
      |iteratedDeriv j (fun s : ℝ => cv T _ F (sp P S (E, pk A (k + s • η)))) 0| ≤ D * ‖pk A η‖ ^ j := by
  have hs : ContDiffOn ℝ O (fun x => cv T _ F (sp (I := I) P S x)) (posF I) := (cvs T _ F hF).comp_contDiffOn (sp_sm P S)
  have hK : IsCompact ((Set.univ.pi fun _ : I => Set.Icc m Y) ×ˢ
      Metric.closedBall (0 : Finset I → V2) (Fintype.card I * |K|)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨D, hD⟩ := bdd_of_compact posF_open hs hK
    (fun x hx c => hm.trans_le (Set.mem_univ_pi.1 hx.1 c).1) j
  refine ⟨D, fun E k η hE hk => ?_⟩
  have hE0 : ∀ c, 0 < E c := fun c => hm.trans_le (hE.1 c)
  have hx : ((E, pk A k) : (I → ℝ) × (Finset I → V2)) ∈ posF I := hE0
  have h1 := line_bound posF_open hs hx ((0 : I → ℝ), pk A η) j
  have e : ∀ s : ℝ, ((E, pk A k) : (I → ℝ) × (Finset I → V2)) + s • ((0 : I → ℝ), pk A η) = (E, pk A (k + s • η)) := fun s => by
    rw [pk_line]
    refine Prod.ext ?_ rfl
    change E + s • (0 : I → ℝ) = E
    rw [smul_zero, add_zero]
  simp only [e] at h1
  have h2 : ‖((0 : I → ℝ), pk A η)‖ = ‖pk A η‖ := by
    rw [Prod.norm_mk, norm_zero]
    exact max_eq_right (norm_nonneg _)
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (hD _ ⟨?_, ?_⟩) (pow_nonneg (norm_nonneg _) j))
  · exact Set.mem_univ_pi.2 fun c => ⟨hE.1 c, (single_le_sum (f := E) (fun c _ => (hE0 c).le) (mem_univ c)).trans hE.2⟩
  · rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun C => pk_norm A hk C

/-- A partition with the largest value for some noise is relevant. -/
lemma rel_of_max {P S : ℝ} (hS : 0 < S) {E : I → ℝ} {k : I → V2} {h : Finset I → ℝ} (hh : ∀ C, |h C| < 1) {a : Part I}
    (hmax : ∀ b, noisy P S E k h b ≤ noisy P S E k h a) : Relevant P S E k a := by
  have hn : ∀ b : Part I, |∑ C ∈ b.parts, h C| ≤ Fintype.card I := fun b => by
    have h1 : |∑ C ∈ b.parts, h C| ≤ ∑ C ∈ b.parts, (1 : ℝ) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun C _ => (hh C).le)
    rw [sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 := b.card_parts_le_card
    rw [card_univ] at h2
    exact h1.trans (by exact_mod_cast h2)
  intro b
  have h1 := hmax b
  unfold noisy at h1
  have hs : 0 ≤ S * P ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left (abs_le.1 (hn a)).2 hs
  have h3 := mul_le_mul_of_nonneg_left (abs_le.1 (hn b)).1 hs
  linarith

lemma rel_exists {P S : ℝ} (hS : 0 < S) (E : I → ℝ) (k : I → V2) : ∃ a : Part I, Relevant P S E k a := by
  obtain ⟨a, -, ha⟩ := seq fun a : Part I => noisy P S E k 0 a
  exact ⟨a, rel_of_max hS (fun C => by simp) ha⟩

/-- `A` contains all relevant partitions. -/
def Cont (P S : ℝ) (E : I → ℝ) (k : I → V2) (A : Finset (Part I)) : Prop := ∀ b, Relevant P S E k b → b ∈ A

lemma lin_pk {P S : ℝ} (hP : 0 < P) (hS : 0 < S) (E : I → ℝ) (k : I → V2) {A : Finset (Part I)} {b : Part I} (hb : b ∈ A)
    (h : Finset I → ℝ) : lin P S b (h + sp P S (E, pk A k)) = noisy P S E k h b := by
  change _ = nz P S E k b h
  rw [nz_eq P S E k hP hS]
  unfold lin
  have e : ∑ C ∈ b.parts, (h + sp P S (E, pk A k)) C = ∑ C ∈ b.parts, (h + sh P S E k) C := by
    refine sum_congr rfl fun C hC => ?_
    simp only [Pi.add_apply, sp, sh, part, pk_of hb hC]
  rw [e]

variable (T : Noise)

/-- The largest value over the partitions of `A`. -/
def FR (P S : ℝ) (A : Finset (Part I)) (u : Finset I → ℝ) : ℝ := ⨆ b : A, lin P S b.1 u

/-- The indicator of the set where `a` wins in `A`. -/
def FW (P S : ℝ) (A : Finset (Part I)) (a : A) : (Finset I → ℝ) → ℝ := (win (fun b : A => lin P S b.1) a).indicator 1

lemma R_cont {P S : ℝ} (hP : 0 < P) (hS : 0 < S) {E : I → ℝ} {k : I → V2} {A : Finset (Part I)} (hA : Cont P S E k A)
    (hne : A.Nonempty) : R T P S E k = cv T _ (FR P S A) (sp P S (E, pk A k)) := by
  have : Nonempty A := hne.to_subtype
  rw [← ipi]
  refine integral_congr_ae ?_
  filter_upwards [aes T (Finset I)] with h hh
  have e : FR P S A (h + sp P S (E, pk A k)) = ⨆ b : A, noisy P S E k h b.1 := by
    unfold FR
    exact iSup_congr fun b => lin_pk hP hS E k b.2 h
  rw [e]
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, hm⟩ := seq fun a : Part I => noisy P S E k h a
    rw [ha]
    exact le_ciSup (f := fun b : A => noisy P S E k h b.1) (Set.finite_range _).bddAbove ⟨a, hA a (rel_of_max hS hh hm)⟩
  · exact ciSup_le fun b => le_ciSup (f := fun b : Part I => noisy P S E k h b) (Set.finite_range _).bddAbove b.1

lemma W_cont {P S : ℝ} (hP : 0 < P) (hS : 0 < S) {E : I → ℝ} {k : I → V2} {A : Finset (Part I)} (hA : Cont P S E k A)
    (a : A) : weight T P S E k a.1 = cv T _ (FW P S A a) (sp P S (E, pk A k)) := by
  rw [← ipi, wit]
  refine integral_congr_ae ?_
  filter_upwards [aes T (Finset I)] with h hh
  have e : h ∈ win (nz P S E k) a.1 ↔ (h + sp P S (E, pk A k)) ∈ win (fun b : A => lin P S b.1) a := by
    change (∀ b, b ≠ a.1 → noisy P S E k h b < noisy P S E k h a.1) ↔
      ∀ b : A, b ≠ a → lin P S b.1 (h + sp P S (E, pk A k)) < lin P S a.1 (h + sp P S (E, pk A k))
    constructor
    · intro H b hb
      rw [lin_pk hP hS E k b.2, lin_pk hP hS E k a.2]
      exact H b.1 fun h1 => hb (Subtype.ext h1)
    · intro H
      have H' : ∀ b ∈ A, b ≠ a.1 → noisy P S E k h b < noisy P S E k h a.1 := fun b hb hba => by
        have h1 := H ⟨b, hb⟩ fun h2 => hba (congrArg Subtype.val h2)
        rwa [lin_pk hP hS E k hb, lin_pk hP hS E k a.2] at h1
      obtain ⟨b₀, -, hm⟩ := seq fun b : Part I => noisy P S E k h b
      have h0 : b₀ = a.1 := by
        by_contra h1
        exact absurd (hm a.1) (not_le.2 (H' b₀ (hA b₀ (rel_of_max hS hh hm)) h1))
      rw [h0] at hm
      intro b hb
      refine lt_of_le_of_ne (hm b) fun h1 => ?_
      have h2 : ∀ c, noisy P S E k h c ≤ noisy P S E k h b := fun c => (hm c).trans h1.symm.le
      exact absurd h1 (H' b (hA b (rel_of_max hS hh h2)) hb).ne
  unfold FW
  by_cases h1 : h ∈ win (nz P S E k) a.1
  · exact (Set.indicator_of_mem h1 1).trans (Set.indicator_of_mem (e.1 h1) 1).symm
  · exact (Set.indicator_of_notMem h1 1).trans (Set.indicator_of_notMem (fun h2 => h1 (e.2 h2)) 1).symm

lemma W_zero {P S : ℝ} (hS : 0 < S) {E : I → ℝ} {k : I → V2} {A : Finset (Part I)} (hA : Cont P S E k A)
    {a : Part I} (ha : a ∉ A) : weight T P S E k a = 0 := by
  rw [wit, ← integral_zero (Finset I → ℝ) ℝ (μ := pm T (Finset I))]
  refine integral_congr_ae ?_
  filter_upwards [aes T (Finset I)] with h hh
  refine Set.indicator_of_notMem (fun h1 => ha (hA a (rel_of_max hS hh fun b => ?_))) 1
  have h2 : ∀ b, b ≠ a → noisy P S E k h b < noisy P S E k h a := h1
  by_cases hb : b = a
  · rw [hb]
  · exact (h2 b hb).le

/-- A partition that is not relevant at `k` is not relevant near `k`. -/
lemma cont_near (P S : ℝ) (E : I → ℝ) (k η : I → V2) {A : Finset (Part I)} (hA : Cont P S E k A) :
    ∀ᶠ s in nhds (0 : ℝ), Cont P S E (k + s • η) A := by
  have hc : ∀ b : Part I, Continuous fun s : ℝ => val P E (k + s • η) b := fun b => by
    unfold val part
    simp only [Pi.add_apply, Pi.smul_apply]
    fun_prop
  have h1 : ∀ b : Part I, ∀ᶠ s in nhds (0 : ℝ), Relevant P S E (k + s • η) b → b ∈ A := fun b => by
    by_cases hb : b ∈ A
    · exact Filter.Eventually.of_forall fun _ _ => hb
    · have h2 : ¬ Relevant P S E k b := fun h => hb (hA b h)
      unfold Relevant at h2
      push Not at h2
      obtain ⟨c, hcb⟩ := h2
      have e : k + (0 : ℝ) • η = k := by rw [zero_smul, add_zero]
      have h3 : ∀ᶠ s in nhds (0 : ℝ), val P E (k + s • η) b <
          val P E (k + s • η) c - 2 * S * P ^ 2 * (Fintype.card I + 1) :=
        (hc b).continuousAt.eventually_lt ((hc c).sub continuous_const).continuousAt (by simpa only [e] using hcb)
      filter_upwards [h3] with s hs hr
      exact absurd (hr c) (not_le.2 hs)
  exact Filter.eventually_all.2 h1

/-- The vectors of the relevant clusters are bounded by `|η|_A`. -/
lemma pk_eta (P S : ℝ) (E : I → ℝ) (k η : I → V2) {A : Finset (Part I)} (hA : ∀ a ∈ A, Relevant P S E k a) :
    ‖pk A η‖ ≤ Real.sqrt (etaSq P S E k η) := by
  classical
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun C => ?_
  by_cases hC : ∃ a ∈ A, C ∈ a.parts
  · obtain ⟨a, ha, hCa⟩ := hC
    rw [pk_of ha hCa]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := single_le_sum (f := fun C => ‖∑ c ∈ C, η c‖ ^ 2) (fun _ _ => sq_nonneg _) hCa
    have h2 := single_le_sum (f := fun a : Part I => if Relevant P S E k a then ∑ C ∈ a.parts, ‖∑ c ∈ C, η c‖ ^ 2 else 0)
      (fun a _ => by
        split_ifs
        · exact sum_nonneg fun _ _ => sq_nonneg _
        · exact le_rfl) (mem_univ a)
    have h3 : etaSq P S E k η = ∑ a : Part I, if Relevant P S E k a then ∑ C ∈ a.parts, ‖∑ c ∈ C, η c‖ ^ 2 else 0 := by
      unfold etaSq
      refine sum_congr rfl fun a _ => ?_
      congr
    rw [h3]
    refine le_trans ?_ h2
    rw [ite_eq_left (hA a ha)]
    exact h1
  · have h1 : pk A η C = 0 := by
      unfold pk
      rw [ite_eq_right hC]
    rw [h1, norm_zero]
    exact Real.sqrt_nonneg _

/-- The local bounds for one type of points. -/
lemma loc_one {m : ℝ} (hm : 0 < m) (Y : ℝ) {P S : ℝ} (hP : 0 < P) (hS : 0 < S) (K : ℝ) (j : ℕ) : ∃ D : ℝ,
    ∀ (E : I → ℝ) (k η : I → V2), Admissible m Y E → (∀ c, ‖k c‖ ≤ K) →
      |iteratedDeriv j (fun s : ℝ => R T P S E (k + s • η)) 0| ≤ D * Real.sqrt (etaSq P S E k η) ^ j ∧
      ∀ a : Part I, |iteratedDeriv j (fun s : ℝ => weight T P S E (k + s • η) a) 0| ≤ D * Real.sqrt (etaSq P S E k η) ^ j := by
  classical
  have mono : ∀ {D D' t x : ℝ}, D ≤ D' → 0 ≤ t → x ≤ D * t ^ j → x ≤ D' * t ^ j := fun h1 h2 h3 =>
    h3.trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg h2 j))
  have q1 : ∃ D, ∀ A : {A : Finset (Part I) // A.Nonempty}, ∀ (E : I → ℝ) (k η : I → V2), Admissible m Y E → (∀ c, ‖k c‖ ≤ K) →
      |iteratedDeriv j (fun s : ℝ => cv T _ (FR P S A.1) (sp P S (E, pk A.1 (k + s • η)))) 0| ≤ D * ‖pk A.1 η‖ ^ j := by
    refine unf (Q := fun (A : {A : Finset (Part I) // A.Nonempty}) D => ∀ (E : I → ℝ) (k η : I → V2), Admissible m Y E →
      (∀ c, ‖k c‖ ≤ K) →
        |iteratedDeriv j (fun s : ℝ => cv T _ (FR P S A.1) (sp P S (E, pk A.1 (k + s • η)))) 0| ≤ D * ‖pk A.1 η‖ ^ j)
      (fun A D D' hD H E k η hE hk => mono hD (norm_nonneg _) (H E k η hE hk)) fun A => ?_
    have : Nonempty A.1 := A.2.to_subtype
    exact loc_bound T _ (lis (fun b : A.1 => lin P S b.1) fun b => lct P S b.1) hm Y P S K j A.1
  have q2 : ∃ D, ∀ B : (Σ A : Finset (Part I), A), ∀ (E : I → ℝ) (k η : I → V2), Admissible m Y E → (∀ c, ‖k c‖ ≤ K) →
      |iteratedDeriv j (fun s : ℝ => cv T _ (FW P S B.1 B.2) (sp P S (E, pk B.1 (k + s • η)))) 0| ≤ D * ‖pk B.1 η‖ ^ j := by
    refine unf (Q := fun (B : (Σ A : Finset (Part I), A)) D => ∀ (E : I → ℝ) (k η : I → V2), Admissible m Y E →
      (∀ c, ‖k c‖ ≤ K) →
        |iteratedDeriv j (fun s : ℝ => cv T _ (FW P S B.1 B.2) (sp P S (E, pk B.1 (k + s • η)))) 0| ≤ D * ‖pk B.1 η‖ ^ j)
      (fun B D D' hD H E k η hE hk => mono hD (norm_nonneg _) (H E k η hE hk)) fun B => ?_
    exact loc_bound T _ (liw (fun b : B.1 => lin P S b.1) (fun b => lct P S b.1) B.2) hm Y P S K j B.1
  obtain ⟨D₁, h1⟩ := q1
  obtain ⟨D₂, h2⟩ := q2
  obtain ⟨D, hD⟩ : ∃ D, D = |D₁| + |D₂| := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hD1 : D₁ ≤ D := by rw [hD]; linarith [le_abs_self D₁, abs_nonneg D₂]
  have hD2 : D₂ ≤ D := by rw [hD]; linarith [le_abs_self D₂, abs_nonneg D₁]
  refine ⟨D, fun E k η hE hk => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset (Part I), ∀ a, a ∈ A ↔ Relevant P S E k a := ⟨univ.filter (Relevant P S E k), fun a => by simp⟩
  have hc : Cont P S E k A := fun b hb => (hA b).2 hb
  have hne : A.Nonempty := (rel_exists hS E k).imp fun a ha => (hA a).2 ha
  have hη := pk_eta P S E k η fun a ha => (hA a).1 ha
  have hn := cont_near P S E k η hc
  have fin : ∀ {x : ℝ}, x ≤ D * ‖pk A η‖ ^ j → x ≤ D * Real.sqrt (etaSq P S E k η) ^ j := fun h =>
    h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hη j) hD0)
  constructor
  · have e : (fun s : ℝ => R T P S E (k + s • η)) =ᶠ[nhds 0]
        fun s => cv T _ (FR P S A) (sp P S (E, pk A (k + s • η))) := by
      filter_upwards [hn] with s hs
      exact R_cont T hP hS hs hne
    rw [e.iteratedDeriv_eq j]
    exact fin (mono hD1 (norm_nonneg _) (h1 ⟨A, hne⟩ E k η hE hk))
  · intro a
    by_cases ha : a ∈ A
    · have e : (fun s : ℝ => weight T P S E (k + s • η) a) =ᶠ[nhds 0]
          fun s => cv T _ (FW P S A ⟨a, ha⟩) (sp P S (E, pk A (k + s • η))) := by
        filter_upwards [hn] with s hs
        exact W_cont T hP hS hs ⟨a, ha⟩
      rw [e.iteratedDeriv_eq j]
      exact fin (mono hD2 (norm_nonneg _) (h2 ⟨A, ⟨a, ha⟩⟩ E k η hE hk))
    · have e : (fun s : ℝ => weight T P S E (k + s • η) a) =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
        filter_upwards [hn] with s hs
        exact W_zero T hS hs ha
      rw [e.iteratedDeriv_eq j]
      have h0 : iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) 0 = 0 := by simp
      rw [h0, abs_zero]
      positivity
end
end IsingCompleteness.Graf.G2
