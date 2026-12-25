-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainGlue
public import IsingCompleteness.Velocity.ChainAsy

/-!
# The glued symbols belong to the class `InS`

The bounds of the derivatives in a direction `η` of the variables `k = E x`: the weights satisfy them by `Graf.R_local`, and the centre of a cluster of a relevant partition moves with the velocity `η_C / E_C`, which is one of the terms of `|η|_A`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {Z : Cut} {P : CalcParam} {c C : ℝ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ} {R s ε : ℝ} {h : ι → κ → Graf.V2 → ℝ}

/-- The positions moved such that `k = E x` changes by `τ η`. -/
noncomputable def dirPt (l : Fin n → Pt) (η : Fin n → Graf.V2) (τ : ℝ) : Fin n → Pt := fun c => ((l c).1, (l c).2.1, (l c).2.2 + (τ / (l c).1) • η c)

lemma dirPt_zero (l : Fin n → Pt) (η : Fin n → Graf.V2) : dirPt l η 0 = l := by funext c; simp [dirPt]

lemma _root_.IsingCompleteness.Room.dir {l : Fin n → Pt} (hl : Room P.m P.Y (1 / 6) l) (η : Fin n → Graf.V2) (τ : ℝ) : Room P.m P.Y (1 / 6) (dirPt l η τ) := hl

lemma continuous_dirPt (l : Fin n → Pt) (η : Fin n → Graf.V2) : Continuous (dirPt l η) := by unfold dirPt; fun_prop

lemma dirPt_k {l : Fin n → Pt} (hl : ∀ c, 0 < (l c).1) (η : Fin n → Graf.V2) (τ : ℝ) (c : Fin n) : (dirPt l η τ c).1 • (dirPt l η τ c).2.2 = (l c).1 • (l c).2.2 + τ • η c := by
  change (l c).1 • ((l c).2.2 + (τ / (l c).1) • η c) = _
  rw [smul_add, smul_smul, mul_div_cancel₀ _ (hl c).ne']

/-! ### Change of the parameter of a line -/

lemma iteratedDeriv_scale {f : ℝ → ℝ} (r : ℝ) (hf : ContDiffAt ℝ (⊤ : ℕ∞) f 0) (N : ℕ) : iteratedFDeriv ℝ N (fun τ => f (r * τ)) 0 = (iteratedFDeriv ℝ N f 0).compContinuousLinearMap fun _ => r • ContinuousLinearMap.id ℝ ℝ := by
  have h1 := iteratedFDeriv_comp_clm (f := f) (r • ContinuousLinearMap.id ℝ ℝ) (x := 0) (by simpa using hf) N
  simpa using h1

lemma norm_smul_id_pow (r : ℝ) (N : ℕ) : ∏ _i : Fin N, ‖r • ContinuousLinearMap.id ℝ ℝ‖ ≤ |r| ^ N := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ N
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le

/-- Bounds with powers of `Λ` are uniform bounds in the variable `τ / Λ'`, `Λ' ≥ Λ`. -/
lemma DB_of_powers {f : ℝ → ℝ} {M : ℕ → ℝ} {Λ Λ' : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Λ') (hΛ' : 0 < Λ') (hf : ContDiffAt ℝ (⊤ : ℕ∞) f 0) (h : ∀ j, |iteratedDeriv j f 0| ≤ M j * Λ ^ j) : DB (fun N => |M N|) (fun τ => f (Λ'⁻¹ * τ)) 0 := by
  refine ⟨?_, fun N => ?_⟩
  · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun τ : ℝ => Λ'⁻¹ * τ) 0 := (contDiff_const.mul contDiff_id).contDiffAt
    exact ContDiffAt.comp (g := f) (0 : ℝ) (by simpa using hf) h1
  · rw [iteratedDeriv_scale Λ'⁻¹ hf N]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have h1 : ‖iteratedFDeriv ℝ N f 0‖ ≤ |M N| * Λ ^ N := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact (h N).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    refine (mul_le_mul h1 (norm_smul_id_pow Λ'⁻¹ N) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc, abs_of_pos (inv_pos.2 hΛ'), ← mul_pow]
    refine mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by positivity) ?_)
    rw [← div_eq_mul_inv, div_le_one hΛ']; exact hΛ

/-- The converse. -/
lemma powers_of_DB {f : ℝ → ℝ} {M : ℕ → ℝ} {Λ' : ℝ} (hΛ' : 0 < Λ') (h : DB M (fun τ => f (Λ'⁻¹ * τ)) 0) (N : ℕ) : ‖iteratedFDeriv ℝ N f 0‖ ≤ M N * Λ' ^ N := by
  have h1 : f = fun τ => (fun τ => f (Λ'⁻¹ * τ)) (Λ' * τ) := by
    funext τ
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ hΛ'.ne', one_mul]
  rw [h1, iteratedDeriv_scale Λ' h.1 N]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_mul (h.2 N) ((norm_smul_id_pow Λ' N).trans (by rw [abs_of_pos hΛ'])) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (h.nonneg N)

/-! ### Relevant partitions -/

/-- The relevance is a closed condition. -/
lemma relevant_closed {n : ℕ} (ε σ : ℝ) (E : Fin n → ℝ) (a : Graf.Part (Fin n)) : IsClosed {k : Fin n → Graf.V2 | Graf.Relevant ε σ E k a} := by
  unfold Graf.Relevant
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun b => isClosed_le ?_ ?_
  · unfold Graf.val Graf.part; fun_prop
  · unfold Graf.val Graf.part; fun_prop

lemma eta_le {ε σ : ℝ} {E : Fin n → ℝ} {k : Fin n → Graf.V2} {a : Graf.Part (Fin n)} (ha : Graf.Relevant ε σ E k a) (η : Fin n → Graf.V2) {D : Finset (Fin n)} (hD : D ∈ a.parts) : ‖∑ c ∈ D, η c‖ ≤ Real.sqrt (Graf.etaSq ε σ E k η) := by
  classical
  refine Real.le_sqrt_of_sq_le ?_
  unfold Graf.etaSq
  have h1 : ‖∑ c ∈ D, η c‖ ^ 2 ≤ ∑ D ∈ a.parts, ‖∑ c ∈ D, η c‖ ^ 2 := Finset.single_le_sum (f := fun D => ‖∑ c ∈ D, η c‖ ^ 2) (fun _ _ => sq_nonneg _) hD
  refine h1.trans ?_
  have h2 : ∀ b : Graf.Part (Fin n), 0 ≤ if Graf.Relevant ε σ E k b then ∑ D ∈ b.parts, ‖∑ c ∈ D, η c‖ ^ 2 else 0 := fun b => by
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  refine le_trans (le_of_eq ?_) ((Finset.single_le_sum (f := fun b : Graf.Part (Fin n) => if Graf.Relevant ε σ E k b then ∑ D ∈ b.parts, ‖∑ c ∈ D, η c‖ ^ 2 else 0) (fun b _ => h2 b) (Finset.mem_univ a)).trans (le_of_eq ?_))
  · exact (ite_eq_left ha).symm
  · exact Finset.sum_congr rfl fun b _ => by congr

/-- The centre of a cluster moves with a constant velocity. -/
lemma cen_dir {l : Fin n → Pt} (hl : ∀ c, 0 < (l c).1) (η : Fin n → Graf.V2) (τ : ℝ) (D : Finset (Fin n)) : cen (dirPt l η τ) D = cen l D + τ • ((∑ c ∈ D, (l c).1)⁻¹ • ∑ c ∈ D, η c) := by
  unfold cen
  simp only [dirPt_k hl]
  change (∑ c ∈ D, (l c).1)⁻¹ • _ = _
  rw [Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, smul_comm τ]

/-! ### The bounds -/

lemma line_DB (y v : Graf.V2) {b : ℝ} (hv : ‖v‖ ≤ b) {f : Graf.V2 → ℝ} {V : ℕ → ℝ} (hV : ∀ x, DB V f x) : DB (fun N => |compB V (fun N => if N = 0 then 0 else 1) N| * (b + 1) ^ N) (fun τ : ℝ => f (y + τ • v)) 0 := by
  have hb : 0 ≤ b := (norm_nonneg v).trans hv
  have hb1 : 0 < b + 1 := by linarith
  -- in the variable `(b + 1) τ` the line has a velocity of at most one
  have h1 : DB (fun N => if N = 0 then (0 : ℝ) else 1) (fun τ : ℝ => (0 : Graf.V2) + ((ContinuousLinearMap.id ℝ ℝ).smulRight ((b + 1)⁻¹ • v)) τ) 0 := by
    refine DB.affine _ _ _ (by simp) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun τ => ?_
    change ‖τ • (b + 1)⁻¹ • v‖ ≤ 1 * ‖τ‖
    rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hb1.le, one_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [inv_mul_le_iff₀ hb1]; linarith
  have h2 := DB.comp (g := fun x => f (y + x)) ((hV _).shift) h1
  refine ⟨?_, fun N => ?_⟩
  · have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun τ : ℝ => y + τ • v) 0 := (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    exact ContDiffAt.comp (g := f) (0 : ℝ) (by simpa using (hV y).1) h3
  · have h4 : DB (compB V fun N => if N = 0 then 0 else 1) (fun τ : ℝ => f (y + ((b + 1)⁻¹ * τ) • v)) 0 := by
      refine h2.congr (Eventually.of_forall fun τ => ?_)
      change _ = f (y + ((0 : Graf.V2) + τ • (b + 1)⁻¹ • v))
      rw [zero_add, smul_smul, mul_comm]
    exact (powers_of_DB (f := fun τ : ℝ => f (y + τ • v)) hb1 h4 N).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

/-- **The bounds in a direction.** -/
lemma exists_glueR_dir (hf : CutFits Z P c C) (hε : 0 < ε) (hb : Bumps R s h) (B : ℝ) : ∃ M : ℕ → ℝ, ∀ (n : ℕ) (o : Fin n → ι) (t : Fin n → κ) (l : Fin n → Pt) (η : Fin n → Graf.V2), Room P.m P.Y (1 / 6) l → (∀ c, ‖(l c).2.2‖ ≤ B) →
    ∀ j, ‖iteratedFDeriv ℝ j (fun τ => glueR Z ε h o t (dirPt l η τ)) 0‖ ≤ M j * Real.sqrt (Graf.etaSq ε Z.σ (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) η) ^ j := by
  have hm := P.m_pos
  have hY : 0 < P.Y := hm.trans_le P.Y_large
  have hF := hf.farH
  obtain ⟨V, hV⟩ := exists_bump_DB hb
  -- the weights
  have hw : ∀ j : ℕ, ∃ A : ℝ, ∀ (n : ℕ) (l : Fin n → Pt) (η : Fin n → Graf.V2) (a : Graf.Part (Fin n)), Room P.m P.Y (1 / 6) l → (∀ c, ‖(l c).2.2‖ ≤ B) →
      |iteratedDeriv j (fun τ => Z.wt ε (dirPt l η τ) a) 0| ≤ A * Real.sqrt (Graf.etaSq ε Z.σ (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) η) ^ j := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine ⟨1, fun n l η a hl hB => ?_⟩
      rw [iteratedDeriv_zero, pow_zero, mul_one, abs_of_nonneg (wt_nonneg _ _ _ _), ← wt_sum Z hε (dirPt l η 0)]
      exact Finset.single_le_sum (f := fun b : Graf.Part (Fin n) => Z.wt ε (dirPt l η 0) b) (fun b _ => wt_nonneg _ _ _ _) (Finset.mem_univ a)
    · obtain ⟨A, hA⟩ := Graf.R_local Z.θ (P.m / 2) (2 * P.Y) ε Z.σ (2 * P.Y * |B|) (by linarith) (by linarith [P.Y_large]) hε Z.σ_pos j hj
      refine ⟨A, fun n l η a hl hB => ?_⟩
      have h1 := (hA (Fin n) (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) η (room_energy hl) fun c => by
        rw [norm_smul, Real.norm_of_nonneg (room_energy_pos hl c).le]
        refine mul_le_mul ?_ ((hB c).trans (le_abs_self B)) (norm_nonneg _) (by linarith)
        exact (hl.adm hm P.Y_large).le hm c).2 a
      refine le_trans (le_of_eq ?_) h1
      congr 2
      funext τ
      unfold Cut.wt
      congr 1
      funext c
      exact dirPt_k (room_energy_pos hl) η τ c
  choose A hA using hw
  let n₀ := ⌊4 * P.Y / P.m⌋₊
  let W : ℕ → ℝ := fun N => |compB V (fun N => if N = 0 then 0 else 1) N| * (2 / P.m + 1) ^ N
  let M₁ : ℕ → ℝ := fun N => ∑ j ∈ Finset.range (n₀ + 1), |powB W j N|
  let M : ℕ → ℝ := fun N => ((2 ^ 2 ^ n₀ : ℕ) : ℝ) * |mulB (fun N => |A N|) M₁ N|
  refine ⟨M, fun n o t l η hl hB j => ?_⟩
  set Λ := Real.sqrt (Graf.etaSq ε Z.σ (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) η) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.sqrt_nonneg _
  have hla := hl.adm hm P.Y_large
  have hpos := room_energy_pos hl
  have hn : n ≤ n₀ := adm_n_le hla hm
  have hcd := continuous_dirPt l η
  -- a slightly larger number
  have key : ∀ Λ' > Λ, ‖iteratedFDeriv ℝ j (fun τ => glueR Z ε h o t (dirPt l η τ)) 0‖ ≤ M j * Λ' ^ j := by
    intro Λ' hΛ'
    have hΛ'0 : 0 < Λ' := hΛ0.trans_lt hΛ'
    refine powers_of_DB hΛ'0 ?_ j
    refine (DB.sum_le (Finset.univ : Finset (Graf.Part (Fin n))) (M := mulB (fun N => |A N|) M₁) (f := fun a τ => Z.wt ε (dirPt l η (Λ'⁻¹ * τ)) a * ∏ D ∈ a.parts, lab h o t (dirPt l η (Λ'⁻¹ * τ)) D) (fun a _ => ?_) (card_part_le (Fin n) (by simpa using hn)))
    have hnonneg : ∀ N, 0 ≤ mulB (fun N => |A N|) M₁ N := fun N =>
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    by_cases h0 : ∀ᶠ τ in nhds (0 : ℝ), Z.wt ε (dirPt l η τ) a = 0
    · have h1 : ∀ᶠ τ in nhds (0 : ℝ), Z.wt ε (dirPt l η (Λ'⁻¹ * τ)) a = 0 := by
        have h3 : Continuous fun τ : ℝ => Λ'⁻¹ * τ := by fun_prop
        have h2 : Tendsto (fun τ : ℝ => Λ'⁻¹ * τ) (nhds 0) (nhds 0) := h3.tendsto' 0 0 (mul_zero _)
        exact h2.eventually h0
      refine ((DB.const (0 : ℝ) (0 : ℝ)).mono (M' := mulB (fun N => |A N|) M₁) fun N => by simpa using hnonneg N).congr ?_
      filter_upwards [h1] with τ hτ
      rw [hτ, zero_mul]
    · -- the partition is relevant
      have hrel : Graf.Relevant ε Z.σ (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) a := by
        have h1 : ∃ᶠ τ in nhds (0 : ℝ), Graf.Relevant ε Z.σ (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2 + τ • η c) a := (Filter.not_eventually.1 h0).mono fun τ hτ => by
          have h2 := Graf.relevant_of_weight Z.θ ε Z.σ Z.σ_pos _ _ a hτ
          have h3 : (fun c => (dirPt l η τ c).1 • (dirPt l η τ c).2.2) = fun c => (l c).1 • (l c).2.2 + τ • η c := funext fun c => dirPt_k hpos η τ c
          rw [h3] at h2
          exact h2
        have h4 : Tendsto (fun τ : ℝ => fun c => (l c).1 • (l c).2.2 + τ • η c) (nhds 0) (nhds fun c => (l c).1 • (l c).2.2) := by
          have h5 : Continuous fun τ : ℝ => fun c => (l c).1 • (l c).2.2 + τ • η c := by fun_prop
          have h6 := h5.tendsto 0
          simpa using h6
        exact (relevant_closed ε Z.σ (fun c => (l c).1) a).mem_of_frequently_of_tendsto h1 h4
      refine (DB_of_powers hΛ0 hΛ'.le hΛ'0 ?_ fun j => hA j n l η a hl hB).mul (DB.prod_le a.parts (fun D hD => ?_) (((a.card_parts_le_card).trans (by simp)).trans hn))
      · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun l => Z.wt ε l a) (dirPt l η 0) := wt_contDiffAt Z hε a fun i => (hl.dir η 0 |> room_energy_pos) i
        have h2 : ContDiff ℝ (⊤ : ℕ∞) (dirPt l η) := by unfold dirPt; fun_prop
        exact h1.comp (0 : ℝ) h2.contDiffAt
      · obtain ⟨c₀, h1⟩ := a.nonempty_of_mem_parts hD
        by_cases h2 : ∃ i j, ∀ c ∈ D, o c = i ∧ t c = j
        · obtain ⟨i, j, h2⟩ := h2
          have hE : P.m / 2 ≤ ∑ c ∈ D, (l c).1 := ((room_energy hl).1 c₀).trans (Finset.single_le_sum (f := fun c => (l c).1) (fun c _ => (hpos c).le) h1)
          have hv : ‖Λ'⁻¹ • (∑ c ∈ D, (l c).1)⁻¹ • ∑ c ∈ D, η c‖ ≤ 2 / P.m := by
            rw [norm_smul, norm_smul, norm_inv, norm_inv, Real.norm_of_nonneg hΛ'0.le, Real.norm_of_nonneg ((half_pos hm).trans_le hE).le]
            have h3 := eta_le hrel η hD
            have h4 : (∑ c ∈ D, (l c).1)⁻¹ ≤ 2 / P.m := by
              rw [inv_le_comm₀ ((half_pos hm).trans_le hE) (by positivity), inv_div]; exact hE
            calc Λ'⁻¹ * ((∑ c ∈ D, (l c).1)⁻¹ * ‖∑ c ∈ D, η c‖) ≤ Λ'⁻¹ * (2 / P.m * Λ') := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul h4 (h3.trans hΛ'.le) (norm_nonneg _) (by positivity)) (by positivity)
              _ = 2 / P.m := by field_simp
          refine (line_DB (cen l D) _ hv (hV i j)).congr (Eventually.of_forall fun τ => ?_)
          change lab h o t (dirPt l η (Λ'⁻¹ * τ)) D = h i j (cen l D + τ • Λ'⁻¹ • (∑ c ∈ D, (l c).1)⁻¹ • ∑ c ∈ D, η c)
          rw [lab_eq ⟨c₀, h1⟩ h2, cen_dir hpos, smul_smul τ, mul_comm τ]
        · refine ((DB.const (0 : ℝ) (0 : ℝ)).mono (M' := W) fun N => by simp only [W, norm_zero, ite_self]; positivity).congr (Eventually.of_forall fun u => ?_)
          by_contra h3
          obtain ⟨i, j, h4, -⟩ := lab_ne h3
          exact h2 ⟨i, j, h4⟩
  have hlim : Tendsto (fun Λ' : ℝ => M j * Λ' ^ j) (nhdsWithin Λ (Set.Ioi Λ)) (nhds (M j * Λ ^ j)) := ((continuous_const.mul (continuous_pow j)).tendsto Λ).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- **The glued symbols belong to the class of `velocity_limit`.** -/
theorem glue_inS (hf : CutFits Z P c C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : Bumps R s h) (hR : 0 ≤ R) (h0 : P.ε₀ ≤ c * ε) (h2 : P.ε₂ + 2 * (C * ε) ≤ s) : ∃ K : ℕ → ℝ, InS Z P {ε} K (Z.glue P.m P.Y ε h) := by
  obtain ⟨K₁, hK₁⟩ := glue_isSym hf hε hε1 hb h0 h2
  have hC : 0 ≤ C * ε := mul_nonneg (zero_le_one.trans hf.C_ge) hε.le
  obtain ⟨K₂, hK₂⟩ := exists_glueR_dir hf hε hb (R + C * ε + 1)
  let K : ℕ → ℝ := fun N => |K₁ N| + |K₂ N| + (R + C * ε)
  have hK : ∀ N, K₁ N ≤ K N := fun N => by have := le_abs_self (K₁ N); have := abs_nonneg (K₂ N); simp only [K]; linarith
  have hS := hK₁.mono hK
  refine ⟨K, fun t ht => ⟨isSym_scaled hS ht, flat_scaled hS (one_pos.trans_le ht)⟩, fun w z n o t l h3 i => ?_, fun j hj w z n o t l η hl => ?_⟩
  · refine (glue_bdd hf hε hb h3 i).trans ?_
    have := abs_nonneg (K₁ 0); have := abs_nonneg (K₂ 0); simp only [K]; linarith
  · rw [Finset.sum_singleton]
    set Λ := Real.sqrt (Graf.etaSq ε Z.σ (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) η) with hΛ
    have hΛ0 : 0 ≤ Λ := Real.sqrt_nonneg _
    have hK0 : 0 ≤ K j := by simp only [K]; positivity
    change ‖iteratedDeriv j (fun τ : ℝ => Z.glue P.m P.Y ε h w z n o t (dirPt l η τ)) 0‖ ≤ K j * Λ ^ j
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    by_cases hs : Function.Surjective (o : Fin n → ι) ∧ Function.Surjective (t : Fin n → κ)
    · by_cases hB : ∀ i, ‖(l i).2.2‖ ≤ R + C * ε + 1
      · have h3 : (fun τ : ℝ => Z.glue P.m P.Y ε h w z n o t (dirPt l η τ)) = fun τ => ((glueR Z ε h o t (dirPt l η τ) : ℝ) : ℂ) := by
          funext τ
          refine (glue_apply _ _ _ _ _ _ _ _ _).trans (ite_eq_left ⟨hl.dir η τ, hs⟩)
        rw [h3]
        have h4 : ContDiffAt ℝ (⊤ : ℕ∞) (fun τ : ℝ => glueR Z ε h o t (dirPt l η τ)) 0 := by
          obtain ⟨M, hM⟩ := exists_glueR_DB (Z := Z) (h := h) hf hε hε1 hb
          have h5 : ContDiffAt ℝ (⊤ : ℕ∞) (fun l => glueR Z ε h o t l) (dirPt l η 0) := contDiffAt_of_movePts (F := fun l => glueR Z ε h o t l) hε.ne' (hM n o t _ (hl.dir η 0)).1
          have h6 : ContDiff ℝ (⊤ : ℕ∞) (dirPt l η) := by unfold dirPt; fun_prop
          exact h5.comp (0 : ℝ) h6.contDiffAt
        have h5 := Complex.ofRealLI.norm_iteratedFDeriv_comp_left h4 (i := j) (by exact_mod_cast le_top)
        refine (le_of_eq h5).trans ((hK₂ n o t l η hl hB j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
        have := le_abs_self (K₂ j); have := abs_nonneg (K₁ j); simp only [K]; linarith
      · -- far away the symbol vanishes in a neighborhood
        push Not at hB
        obtain ⟨i, hi⟩ := hB
        have h3 : ∀ᶠ τ in nhds (0 : ℝ), R + C * ε < ‖(dirPt l η τ i).2.2‖ := by
          have h4 : Continuous fun τ => ‖(dirPt l η τ i).2.2‖ := by unfold dirPt; fun_prop
          refine h4.continuousAt.eventually (lt_mem_nhds ?_)
          change R + C * ε < ‖(dirPt l η 0 i).2.2‖
          rw [dirPt_zero]; linarith
        have h4 : (fun τ : ℝ => Z.glue P.m P.Y ε h w z n o t (dirPt l η τ)) =ᶠ[nhds 0] fun _ => (0 : ℂ) := by
          filter_upwards [h3] with τ hτ
          by_contra h5
          exact absurd (glue_bdd hf hε hb h5 i) (not_le.2 hτ)
        rw [(h4.iteratedFDeriv ℝ j).eq_of_nhds]
        have h5 := (DB.const (0 : ℂ) (0 : ℝ)).2 j
        simp only [norm_zero, ite_self] at h5
        exact h5.trans (by positivity)
    · have h4 : (fun τ : ℝ => Z.glue P.m P.Y ε h w z n o t (dirPt l η τ)) = fun _ => (0 : ℂ) := by
        funext τ
        exact (glue_apply _ _ _ _ _ _ _ _ _).trans (ite_eq_right fun h' => hs h'.2)
      rw [h4]
      have h5 := (DB.const (0 : ℂ) (0 : ℝ)).2 j
      simp only [norm_zero, ite_self] at h5
      exact h5.trans (by positivity)

end IsingCompleteness.VelMain
