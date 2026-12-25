-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainScales

/-!
# Functions of configurations with at least two clusters

Suppose that the glued symbols of at least two separated discs give nothing on the sequence `w`. Then a function `f` of the configuration gives nothing if all relevant partitions have at least two clusters wherever `f` does not vanish.
The proof is an induction on the number of clusters: at a much smaller resolution either a relevant partition has the same number `j` of clusters, then the configuration consists of `j` tight clusters with large distances, or all have more clusters.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {Z : Cut} {P : CalcParam} {c C : ℝ} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

/-- The glued symbols of at least two separated discs give nothing on the sequence `w`. -/
def DiscNull (𝒞 : Calculus Em P) (Z : Cut) (c C : ℝ) (w : ℝ → T.Fam (Idx.single Unit)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 8 * P.ε₂ ≤ c * ε → ∀ j : ℕ, 2 ≤ j → ∀ (d : Fin j → Graf.V2) (s : ℝ) (h : Fin j → Graf.V2 → ℝ), (∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i)) → (∀ i x, |h i x| ≤ 1) → (∀ i x, h i x ≠ 0 → ‖x - d i‖ ≤ s) →
    (∀ i i', i ≠ i' → 20 * s ≤ ‖d i - d i'‖) → 8 * (C * ε) ≤ s → Null 𝒞 (Z.glue P.m P.Y ε fun (_ : Unit) i => h i) w

lemma dg_const_isSym (P : CalcParam) (a : ℂ) : IsSym P (fun N => if N = 0 then ‖a‖ else 0) 1 1 (dg fun _ _ => a) := by
  refine FunSym.isSym (L := 1) (A := 1) ⟨zero_le_one, fun _ _ _ => rfl, fun _ => contDiffOn_const, fun N n l _ => ?_, fun _ _ _ _ _ _ _ _ _ => rfl⟩ one_pos (Idx.single Unit)
  rw [Real.one_rpow, mul_one, mul_one]
  exact (DB.const a (0 : Fin n → Pt)).2 N

lemma dg_isSym_mul {K K' : ℕ → ℝ} {f g : ∀ n, (Fin n → Pt) → ℂ} (hf : IsSym P K 1 1 (dg f)) (hg : IsSym P K' 1 1 (dg g)) : ∃ K'' : ℕ → ℝ, IsSym P K'' 1 1 (dg fun n l => f n l * g n l) := by
  have h := isSym_comp hg hf
  rw [dg_comp] at h
  exact ⟨_, h⟩

/-- The value of the glued symbol for the labels `t`. -/
noncomputable def gv (Z : Cut) (ε : ℝ) {j : ℕ} (h : Fin j → Graf.V2 → ℝ) {n : ℕ} (l : Fin n → Pt) (t : Fin n → Fin j) : ℝ := by
  classical exact if Function.Surjective t then glueR Z ε (fun (_ : Unit) i => h i) (fun _ => ()) t l else 0

/-- `F⁺ g F` for a function `g` and a glued symbol `F` is the function `g ∑_t F_t²`. -/
lemma glue_sandwich (Z : Cut) (P : CalcParam) (ε : ℝ) {j : ℕ} (h : Fin j → Graf.V2 → ℝ) (g : ∀ n, (Fin n → Pt) → ℂ) (hg : ∀ n l, g n l ≠ 0 → Room P.m P.Y (1 / 6) l) :
    ((dg g).comp (Z.glue P.m P.Y ε fun (_ : Unit) i => h i).adj).comp (Z.glue P.m P.Y ε fun (_ : Unit) i => h i) = dg fun n l => g n l * ((∑ t : Fin n → Fin j, gv Z ε h l t ^ 2 : ℝ) : ℂ) := by
  classical
  funext w z n o t l
  refine (comp_single _ _ w z o t l).trans (Eq.trans ?_ (dg_apply _ w z o t l).symm)
  have ho : ∀ o : Fin n → Unit, o = fun _ => () := fun o => funext fun _ => rfl
  by_cases hs : Function.Surjective (o : Fin n → Unit)
  · refine Eq.trans ?_ (ite_eq_left hs).symm
    by_cases hr : Room P.m P.Y (1 / 6) l
    · rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e1 : Z.glue P.m P.Y ε (fun (_ : Unit) i => h i) w () n o a l = ((gv Z ε h l a : ℝ) : ℂ) := by
        refine (glue_apply P.m P.Y ε (fun (_ : Unit) i => h i) w () o a l).trans ?_
        rw [ho o] at hs ⊢
        unfold gv
        by_cases ha : Function.Surjective a
        · rw [ite_eq_left ⟨hr, hs, ha⟩, ite_eq_left ha]
        · rw [ite_eq_right fun h' => ha h'.2.2, ite_eq_right ha, Complex.ofReal_zero]
      have e2 : (dg g).comp (Z.glue P.m P.Y ε fun (_ : Unit) i => h i).adj () z n a t l = g n l * ((gv Z ε h l a : ℝ) : ℂ) := by
        have ht : t = o := funext fun _ => rfl
        refine (IsingCompleteness.diag_comp (I := Idx.single (Fin j)) (J := Idx.single Unit) g (Z.glue P.m P.Y ε fun (_ : Unit) i => h i).adj () z a t l fun _ => (surj_unit o t).1 hs).trans ?_
        congr 1
        change star (Z.glue P.m P.Y ε (fun (_ : Unit) i => h i) z () n t a l) = _
        have e3 : Z.glue P.m P.Y ε (fun (_ : Unit) i => h i) z () n t a l = ((gv Z ε h l a : ℝ) : ℂ) := by rw [← e1]; rfl
        rw [e3]
        exact Complex.conj_ofReal _
      refine (congrArg₂ (· * ·) e2 e1).trans ?_
      push_cast; ring
    · -- no room: the function vanishes
      have h0 : g n l = 0 := by_contra fun h' => hr (hg n l h')
      rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun a _ => ?_
      have e1 : Z.glue P.m P.Y ε (fun (_ : Unit) i => h i) w () n o a l = 0 := (glue_apply P.m P.Y ε (fun (_ : Unit) i => h i) w () o a l).trans (ite_eq_right fun h' => hr h'.1)
      exact mul_eq_zero_of_right _ e1
  · refine Eq.trans ?_ (ite_eq_right hs).symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have e1 : Z.glue P.m P.Y ε (fun (_ : Unit) i => h i) w () n o a l = 0 := (glue_apply P.m P.Y ε (fun (_ : Unit) i => h i) w () o a l).trans (ite_eq_right fun h' => hs h'.2.1)
    exact mul_eq_zero_of_right _ e1

section null
variable {𝒞 : Calculus Em P} {w : ℝ → T.Fam (Idx.single Unit)} {y : ℝ}

/-- **Tight clusters with large distances.** -/
lemma tight_null (hf : CutFits Z P c C) (hdisc : DiscNull 𝒞 Z c C w) (hw : AS Em P.δ y w) (hy : y ≤ P.Y) {ε ρ B : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hε₂ : 8 * P.ε₂ ≤ c * ε) (hρ : 8 * (C * ε) ≤ 2 * ρ) {j : ℕ} (hj : 2 ≤ j) {f : ∀ n, (Fin n → Pt) → ℂ} {K : ℕ → ℝ}
    (hfS : IsSym P K 1 1 (dg f)) (hsupp : ∀ n l, f n l ≠ 0 → Room P.m P.Y (1 / 6) l ∧ ∃ a : Graf.Part (Fin n), a.parts.card = j ∧ (∀ b : Graf.Part (Fin n), Z.wt ε l b ≠ 0 → b = a) ∧ (∀ D ∈ a.parts, ‖cen l D‖ ≤ B) ∧
      ∀ D ∈ a.parts, ∀ D' ∈ a.parts, D ≠ D' → 44 * ρ ≤ ‖cen l D - cen l D'‖) : Null 𝒞 (dg f) w := by
  classical
  have hC1 := hf.C_ge
  have hCε : ε ≤ C * ε := le_mul_of_one_le_left hε.le hC1
  have hρ0 : 0 < ρ := by linarith
  have hcε : c * ε ≤ ε := mul_le_of_le_one_left hε.le hf.c_le
  have hε₀ := P.ε₀_small
  have hε₀' := P.ε₀_pos
  obtain ⟨M, hM, hwb⟩ := hw.bdd
  let good : (Fin j → ℤ × ℤ) → Prop := fun z => ∀ i i', i ≠ i' → 20 * (2 * ρ) ≤ ‖ρ • ptZ (z i) - ρ • ptZ (z i')‖
  let g : ∀ n, (Fin n → Pt) → ℂ := fun n l => ((j.factorial : ℝ) : ℂ)⁻¹ * f n l
  obtain ⟨Kg, hKg⟩ := dg_isSym_mul (dg_const_isSym P ((j.factorial : ℝ) : ℂ)⁻¹) hfS
  let p : (Fin j → ℤ × ℤ) → ∀ n, (Fin n → Pt) → ℂ := fun z n l => g n l * ((∑ t : Fin n → Fin j, gv Z ε (winB Z ρ z) l t ^ 2 : ℝ) : ℂ)
  have hg : ∀ n l, g n l ≠ 0 → Room P.m P.Y (1 / 6) l := fun n l h => (hsupp n l (right_ne_zero_of_mul h)).1
  -- good positions
  have hgood : ∀ z, good z → (∃ K' : ℕ → ℝ, IsSym P K' 1 1 (dg (p z))) ∧ Null 𝒞 (dg (p z)) w := by
    intro z hz
    have hb : Bumps (2 * ρ + ∑ i, ‖ρ • ptZ (z i)‖) (36 * ρ) fun (_ : Unit) i => winB Z ρ z i :=
      ⟨fun _ i => winB_smooth z i, fun _ i x => win_le_one Z _, fun _ i x hx => by
        have h1 := winB_ne hρ0 hx
        have h2 : ‖ρ • ptZ (z i)‖ ≤ ∑ i, ‖ρ • ptZ (z i)‖ := Finset.single_le_sum (f := fun i => ‖ρ • ptZ (z i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
        have h3 := norm_sub_norm_le x (ρ • ptZ (z i))
        linarith, fun _ i _ i' x x' hx hx' hne => by
        have h1 := winB_ne hρ0 hx
        have h2 := winB_ne hρ0 hx'
        have h3 := hz i i' fun e => hne (by rw [e])
        have h4 : ρ • ptZ (z i) - ρ • ptZ (z i') = (x - x') - (x - ρ • ptZ (z i)) + (x' - ρ • ptZ (z i')) := by abel
        have h5 : ‖ρ • ptZ (z i) - ρ • ptZ (z i')‖ ≤ ‖x - x'‖ + ‖x - ρ • ptZ (z i)‖ + ‖x' - ρ • ptZ (z i')‖ := by rw [h4]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        linarith⟩
    obtain ⟨K₁, h1⟩ := glue_isSym hf hε hε1 hb (by linarith) (by linarith)
    have h2 := isSym_comp h1.adj hKg
    have h3 := isSym_comp h1 h2
    have e := glue_sandwich Z P ε (winB Z ρ z) g hg
    rw [e] at h3
    refine ⟨⟨_, h3⟩, null_comp h1 h2 h3 e (fun _ _ _ _ _ _ _ h0 i => glue_bdd hf hε hb h0 i) hy hw ?_⟩
    exact hdisc ε hε hε1 hε₂ j hj (fun i => ρ • ptZ (z i)) (2 * ρ) (winB Z ρ z) (fun i => winB_smooth z i) (fun i x => win_le_one Z _) (fun i x hx => winB_ne hρ0 hx) hz hρ
  -- the sum over the good positions
  have hsum := null_sum (𝒞 := 𝒞) ((boxZ ρ B j).filter good) (fun z => dg (p z)) (fun z hz => (hgood z (Finset.mem_filter.1 hz).2).1) hM hwb fun z hz => (hgood z (Finset.mem_filter.1 hz).2).2
  have key : ∀ n l, (Function.Surjective fun _ : Fin n => ()) → ∑ z ∈ (boxZ ρ B j).filter good, p z n l = f n l := by
    intro n l hs
    by_cases h0 : f n l = 0
    · rw [h0]; exact Finset.sum_eq_zero fun z _ => by simp only [p, g, h0, mul_zero, zero_mul]
    obtain ⟨hl, a, haj, ha, haB, hasep⟩ := hsupp n l h0
    rw [Finset.sum_filter_of_ne fun z _ hz => ?_]
    · simp only [p]
      rw [← Finset.mul_sum, ← Complex.ofReal_sum]
      have h1 := sum_glue_sq (ρ := ρ) hε hρ0 hl haj ha haB hs
      have h2 : ∑ z ∈ boxZ ρ B j, ∑ t : Fin n → Fin j, gv Z ε (winB Z ρ z) l t ^ 2 = j.factorial := by
        rw [← h1]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
        unfold gv
        congr
      rw [h2]
      simp only [g]
      have h3 : ((j.factorial : ℝ) : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      field_simp
    · -- positions with a nonzero value are good
      have h1 : ∑ t : Fin n → Fin j, gv Z ε (winB Z ρ z) l t ^ 2 ≠ 0 := fun h => hz (by simp only [p, h, Complex.ofReal_zero, mul_zero])
      obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      have h2 : gv Z ε (winB Z ρ z) l t ≠ 0 := fun h => ht (by rw [h]; ring)
      unfold gv at h2
      split_ifs at h2 with hts
      · rw [glueR_eq hε fun b hb => by rw [ha b hb], Finset.prod_ne_zero_iff] at h2
        have h3 : ∀ x, winB Z ρ z (t x) (cen l (a.part x)) ≠ 0 ∧ ∀ y ∈ a.part x, t y = t x := fun x => by
          obtain ⟨_, i, h4, h5⟩ := lab_ne (h2 _ (a.part_mem.2 (Finset.mem_univ x)))
          have h6 := (h4 x (part_nonempty a x)).2
          rw [h6]
          exact ⟨h5, fun y hy => (h4 y hy).2⟩
        intro i i' hii
        obtain ⟨x, rfl⟩ := hts i
        obtain ⟨x', rfl⟩ := hts i'
        have h4 := hasep _ (a.part_mem.2 (Finset.mem_univ x)) _ (a.part_mem.2 (Finset.mem_univ x')) fun e => hii ((h3 x').2 x (by rw [← e]; exact part_nonempty a x))
        have h5 := winB_ne hρ0 (h3 x).1
        have h6 := winB_ne hρ0 (h3 x').1
        set y₁ := cen l (a.part x)
        set y₂ := cen l (a.part x')
        have h7 : y₁ - y₂ = (ρ • ptZ (z (t x)) - ρ • ptZ (z (t x'))) + (y₁ - ρ • ptZ (z (t x))) - (y₂ - ρ • ptZ (z (t x'))) := by abel
        have h8 : ‖y₁ - y₂‖ ≤ ‖ρ • ptZ (z (t x)) - ρ • ptZ (z (t x'))‖ + ‖y₁ - ρ • ptZ (z (t x))‖ + ‖y₂ - ρ • ptZ (z (t x'))‖ := by rw [h7]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        linarith
      · exact absurd rfl h2
  have e : (fun w z n o t l => ∑ z' ∈ (boxZ ρ B j).filter good, dg (p z') w z n o t l : Sym (Idx.single Unit) (Idx.single Unit)) = dg f := by
    funext w z n o t l
    refine Eq.trans (Finset.sum_congr rfl fun z' _ => dg_apply (p z') w z o t l) (Eq.trans ?_ (dg_apply f w z o t l).symm)
    by_cases hs : Function.Surjective (o : Fin n → Unit)
    · exact (Finset.sum_congr rfl fun z' _ => ite_eq_left hs).trans ((key n l hs).trans (ite_eq_left hs).symm)
    · exact (Finset.sum_eq_zero fun z' _ => ite_eq_right hs).trans (ite_eq_right hs).symm
  have h1 := hsum.2
  rwa [e] at h1

/-- **At least two clusters.** `i` bounds the number of clusters from below: there are at least `n₀ + 1 - i`, where `n₀` is the largest number of points. -/
theorem null_many (hf : CutFits Z P c C) (hdisc : DiscNull 𝒞 Z c C w) (hw : AS Em P.δ y w) (hy : y ≤ P.Y) {B : ℝ} : ∀ (i : ℕ) (ε : ℝ) (f : ∀ n, (Fin n → Pt) → ℂ) (K : ℕ → ℝ), 0 < ε → ε ≤ 1 → 8 * P.ε₂ ≤ c * (ε * (c / (400 * C)) ^ (3 * i)) → IsSym P K 1 1 (dg f) →
    (∀ n l, f n l ≠ 0 → Room P.m P.Y (1 / 6) l ∧ ∀ x, ‖(l x).2.2‖ ≤ B) → (∀ n l, f n l ≠ 0 → ∀ a : Graf.Part (Fin n), Z.wt ε l a ≠ 0 → ⌊4 * P.Y / P.m⌋₊ + 1 ≤ a.parts.card + i ∧ 2 ≤ a.parts.card) → Null 𝒞 (dg f) w := by
  have hc := hf.c_pos
  have hC1 := hf.C_ge
  have hC0 : 0 < C := one_pos.trans_le hC1
  set q : ℝ := c / (400 * C) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 / 400 := by
    rw [hq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hf.c_le]
  have hCq : C * q = c / 400 := by rw [hq]; field_simp
  have hε₀ := P.ε₀_small
  have hε₀' := P.ε₀_pos
  obtain ⟨M, hM, hwb⟩ := hw.bdd
  have hzero : ∀ (f : ∀ n, (Fin n → Pt) → ℂ) (K : ℕ → ℝ), IsSym P K 1 1 (dg f) → (∀ n l, f n l = 0) → Null 𝒞 (dg f) w := fun f K hS h0 =>
    null_zero_room hS (fun w z n o t l _ => by_contra fun h => (dg_ne h).2 (h0 n l)) hM hwb
  intro i
  induction i with
  | zero =>
    intro ε f K hε hε1 _ hS hB hcard
    refine hzero f K hS fun n l => by_contra fun h => ?_
    obtain ⟨a, ha⟩ := exists_wt (Z := Z) hε l
    have h1 := (hcard n l h a ha).1
    have h2 := card_parts_le_n a
    have h3 := (hB n l h).1.n_le P.m_pos P.Y_large
    omega
  | succ i ih =>
    intro ε f K hε hε1 hε₂ hS hB hcard
    set n₀ := ⌊4 * P.Y / P.m⌋₊ with hn₀
    let j := n₀ - i
    -- the resolutions
    have hpow : q ^ (3 * (i + 1)) = q ^ 3 * q ^ (3 * i) := by rw [← pow_add]; congr 1; ring
    have hpi : q ^ (3 * i) ≤ 1 := pow_le_one₀ hq0.le (by linarith)
    have hpi0 : 0 < q ^ (3 * i) := by positivity
    have hq2 : q ^ 3 ≤ q ^ 2 := pow_le_pow_of_le_one hq0.le (by linarith) (by norm_num)
    have hq21 : q ^ 2 ≤ q := by rw [sq]; exact mul_le_of_le_one_left hq0.le (by linarith)
    have hP3 : 8 * P.ε₂ ≤ c * (ε * q ^ 3) := by
      refine hε₂.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hpi) hε.le
    have hP2 : 8 * P.ε₂ ≤ c * (ε * q ^ 2) := hP3.trans (by gcongr)
    have hP1 : 8 * P.ε₂ ≤ c * (ε * q) := hP2.trans (by gcongr)
    have hε2 : 0 < ε * q ^ 2 := by positivity
    have hε3 : 0 < ε * q ^ 3 := by positivity
    have hεq : 0 < ε * q := by positivity
    have hεq1 : ε * q ≤ 1 := mul_le_one₀ hε1 hq0.le (by linarith)
    have r1 : C * (ε * q) < c * ε := by
      have : C * (ε * q) = c / 400 * ε := by rw [← hCq]; ring
      rw [this]; nlinarith [mul_pos hc hε]
    have r2 : C * (ε * q ^ 2) < c * (ε * q) := by
      have : C * (ε * q ^ 2) = c / 400 * (ε * q) := by rw [← hCq]; ring
      rw [this]; nlinarith [mul_pos hc hεq]
    have r3 : C * (ε * q ^ 3) < c * (ε * q ^ 2) := by
      have : C * (ε * q ^ 3) = c / 400 * (ε * q ^ 2) := by rw [← hCq]; ring
      rw [this]; nlinarith [mul_pos hc hε2]
    obtain ⟨K₁, hK₁⟩ := numW_isSym hf hε2 (by linarith [mul_pos hc hε2]) fun k => k = j
    obtain ⟨K₂, hK₂⟩ := numW_isSym hf hε2 (by linarith [mul_pos hc hε2]) fun k => ¬ k = j
    obtain ⟨K₃, hK₃⟩ := dg_isSym_mul hS hK₁
    obtain ⟨K₄, hK₄⟩ := dg_isSym_mul hS hK₂
    have hsplit : dg f = symAdd (dg fun n l => f n l * ((numW Z (ε * q ^ 2) (fun k => k = j) l : ℝ) : ℂ)) (dg fun n l => f n l * ((numW Z (ε * q ^ 2) (fun k => ¬ k = j) l : ℝ) : ℂ)) := by
      funext w z n o t l
      refine (dg_apply f w z o t l).trans (Eq.trans ?_ (congrArg₂ (· + ·) (dg_apply (fun n l => f n l * ((numW Z (ε * q ^ 2) (fun k => k = j) l : ℝ) : ℂ)) w z o t l) (dg_apply (fun n l => f n l * ((numW Z (ε * q ^ 2) (fun k => ¬ k = j) l : ℝ) : ℂ)) w z o t l)).symm)
      have h1 := numW_compl (Z := Z) hε2 (fun k => k = j) l
      by_cases hs : Function.Surjective (o : Fin n → Unit)
      · refine (ite_eq_left hs).trans (Eq.trans ?_ (congrArg₂ (· + ·) (ite_eq_left hs) (ite_eq_left hs)).symm)
        rw [← mul_add, ← Complex.ofReal_add, h1, Complex.ofReal_one, mul_one]
      · exact (ite_eq_right hs).trans (((congrArg₂ (· + ·) (ite_eq_right hs) (ite_eq_right hs)).trans (add_zero _)).symm)
    rw [hsplit]
    refine Null.add hK₃ hK₄ ?_ ?_
    · -- `j` clusters
      have hstr : ∀ n l, f n l * ((numW Z (ε * q ^ 2) (fun k => k = j) l : ℝ) : ℂ) ≠ 0 → Room P.m P.Y (1 / 6) l ∧ (∀ x, ‖(l x).2.2‖ ≤ B) ∧ ∃ a : Graf.Part (Fin n), a.parts.card = j ∧ 2 ≤ j ∧ Z.wt (ε * q ^ 2) l a ≠ 0 ∧ Z.wt ε l a ≠ 0 ∧ ∀ b : Graf.Part (Fin n), Z.wt (ε * q) l b ≠ 0 → b = a := by
        intro n l h0
        have hf0 := left_ne_zero_of_mul h0
        obtain ⟨hl, hlB⟩ := hB n l hf0
        obtain ⟨a, haj, ha⟩ := numW_ne (p := fun k => k = j) (by exact_mod_cast right_ne_zero_of_mul h0)
        -- everything between the two resolutions is the same partition
        have hsame : ∀ (r : ℝ) (b : Graf.Part (Fin n)), 0 < r → C * (ε * q ^ 2) < c * r → C * r < c * ε ∨ r = ε → Z.wt r l b ≠ 0 → a = b := by
          intro r b hr h1 h2 hb
          have h3 := refine_of_scales hf hl hε2 hr h1 ha hb
          refine eq_of_refine h3 ?_
          have h4 : n₀ + 1 ≤ b.parts.card + (i + 1) := by
            rcases h2 with h2 | h2
            · obtain ⟨b', hb'⟩ := exists_wt (Z := Z) hε l
              have h5 := card_le_of_refine (refine_of_scales hf hl hr hε h2 hb hb')
              have h6 := (hcard n l hf0 b' hb').1
              omega
            · rw [h2] at hb; exact (hcard n l hf0 b hb).1
          have h7 : a.parts.card = n₀ - i := haj
          omega
        obtain ⟨b, hb⟩ := exists_wt (Z := Z) hε l
        have hab := hsame ε b hε (r2.trans (by nlinarith [mul_pos hc hε])) (Or.inr rfl) hb
        have h2 : 2 ≤ j := by
          have h3 := (hcard n l hf0 b hb).2
          rw [← hab] at h3
          exact le_of_le_of_eq h3 haj
        exact ⟨hl, hlB, a, haj, h2, ha, by rw [hab]; exact hb, fun b' hb' => (hsame (ε * q) b' hεq r2 (Or.inl r1) hb').symm⟩
      by_cases hj : 2 ≤ j
      · refine tight_null (ρ := c * ε / 100) (B := B + C) hf hdisc hw hy hεq hεq1 hP1 (le_of_eq ?_) hj hK₃ fun n l h0 => ?_
        · have : C * (ε * q) = c / 400 * ε := by rw [← hCq]; ring
          rw [this]; ring
        · obtain ⟨hl, hlB, a, haj, -, ha2, ha1, hab⟩ := hstr n l h0
          have hpos := room_energy_pos hl
          have hC2 : C * (ε * q ^ 2) ≤ c * ε / 400 := by
            have : C * (ε * q ^ 2) = c * ε / 400 * q := by
              have h1 : C * (ε * q ^ 2) = (C * q) * (ε * q) := by ring
              rw [h1, hCq]; ring
            rw [this]
            exact mul_le_of_le_one_right (by positivity) (by linarith)
          have hcen : ∀ D ∈ a.parts, ∀ x ∈ D, ‖(l x).2.2 - cen l D‖ ≤ C * (ε * q ^ 2) := fun D hD x hx =>
            cen_dist (fun j _ => hpos j) hx fun x' hx' => (hf.far (Fin n) _ l a hε2 (room_energy hl).1 (room_energy hl).2 ha2 x x').1 ⟨D, hD, hx, hx'⟩
          have hcC : c * ε / 400 ≤ C := by nlinarith [hf.c_le, mul_le_one₀ hf.c_le hε.le hε1]
          refine ⟨hl, a, haj, hab, fun D hD => ?_, fun D hD D' hD' hne => ?_⟩
          · obtain ⟨x, hx⟩ := a.nonempty_of_mem_parts hD
            have h1 := norm_sub_norm_le (cen l D) (l x).2.2
            rw [norm_sub_rev] at h1
            linarith [hcen D hD x hx, hlB x]
          · obtain ⟨x, hx⟩ := a.nonempty_of_mem_parts hD
            obtain ⟨x', hx'⟩ := a.nonempty_of_mem_parts hD'
            have h1 := (hf.far (Fin n) _ l a hε (room_energy hl).1 (room_energy hl).2 ha1 x x').2 fun ⟨E, hE, h2, h3⟩ => hne ((a.eq_of_mem_parts hD hE hx h2).trans (a.eq_of_mem_parts hE hD' h3 hx'))
            have h2 := hcen D hD x hx
            have h3 := hcen D' hD' x' hx'
            have h4 : (l x).2.2 - (l x').2.2 = (cen l D - cen l D') + ((l x).2.2 - cen l D) - ((l x').2.2 - cen l D') := by abel
            have h5 : ‖(l x).2.2 - (l x').2.2‖ ≤ ‖cen l D - cen l D'‖ + ‖(l x).2.2 - cen l D‖ + ‖(l x').2.2 - cen l D'‖ := by rw [h4]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            nlinarith [mul_pos hc hε]
      · exact hzero _ _ hK₃ fun n l => by_contra fun h0 => hj (by obtain ⟨-, -, a, -, h2, -⟩ := hstr n l h0; exact h2)
    · -- more clusters
      refine ih (ε * q ^ 3) _ K₄ hε3 (mul_le_one₀ hε1 (by positivity) (pow_le_one₀ hq0.le (by linarith))) ?_ hK₄ (fun n l h0 => hB n l (left_ne_zero_of_mul h0)) fun n l h0 a ha => ?_
      · rw [hpow] at hε₂
        refine hε₂.trans (le_of_eq (by ring))
      · have hf0 := left_ne_zero_of_mul h0
        obtain ⟨hl, -⟩ := hB n l hf0
        obtain ⟨a', haj, ha'⟩ := numW_ne (p := fun k => ¬ k = j) (by exact_mod_cast right_ne_zero_of_mul h0)
        obtain ⟨b, hb⟩ := exists_wt (Z := Z) hε l
        have h1 := card_le_of_refine (refine_of_scales hf hl hε3 hε2 r3 ha ha')
        have h2 := card_le_of_refine (refine_of_scales hf hl hε2 hε (r2.trans (by nlinarith [mul_pos hc hε])) ha' hb)
        have h3 := hcard n l hf0 b hb
        have h4 : ¬ a'.parts.card = n₀ - i := haj
        constructor <;> omega

end null

end IsingCompleteness.VelMain
