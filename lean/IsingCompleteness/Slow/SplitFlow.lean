-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitSym

/-!
# The symbol of the splitting map at moved positions

The difference of the symbol at the positions after the time `τ` and the symbol itself is a symbol of amplitude `1 / L`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The configuration after the time `τ`. -/
noncomputable def flowPt (τ : ℝ) {n : ℕ} (l : Fin n → Pt) : Fin n → Pt := fun c => ((l c).1, (l c).2.1, (l c).2.2 + (τ / (l c).1) • (l c).2.1)

section
variable {n : ℕ} {m Y : ℝ}

theorem flowPt_zero (l : Fin n → Pt) : flowPt 0 l = l := by funext c; simp [flowPt]

theorem Room.flow {l : Fin n → Pt} (h : Room m Y (1 / 6) l) (τ : ℝ) : Room m Y (1 / 6) (flowPt τ l) := h

theorem Room.pos {l : Fin n → Pt} (h : Room m Y (1 / 6) l) (hm : 0 < m) (c : Fin n) : 0 < (l c).1 := by have := (h.1 c).1; linarith

/-- The points move by at most `2` in a unit of time. -/
theorem Room.norm_step {l : Fin n → Pt} (h : Room m Y (1 / 6) l) (hm : 0 < m) {τ : ℝ} (hτ : |τ| ≤ 1) (c : Fin n) : ‖(τ / (l c).1) • (l c).2.1‖ ≤ 2 := by
  have h0 := h.pos hm c
  have h1 := (h.1 c).2
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos h0, div_mul_eq_mul_div, div_le_iff₀ h0]
  nlinarith [norm_nonneg (l c).2.1, abs_nonneg τ]

/-- The positions, energies and momenta after the time `s`, in units of the scale. -/
noncomputable def driftMap (n : ℕ) (z : (Fin n → Pt) × ℝ) : Fin n → Pt := fun c => ((z.1 c).1, (z.1 c).2.1, (z.1 c).2.2 + z.2 • ((z.1 c).1⁻¹ • (z.1 c).2.1))

theorem exists_drift_DB (hm : 0 < m) : ∃ M : ℕ → ℝ, ∀ (n : ℕ) (l : Fin n → Pt) (s : ℝ), n ≤ ⌊4 * Y / m⌋₊ → (∀ c, m / 2 ≤ (l c).1 ∧ (l c).1 ≤ 2 * Y ∧ ‖(l c).2.1‖ ≤ 4 * Y ∧ (l c).2.2 = 0) → |s| ≤ 1 → DB M (driftMap n) (l, s) := by
  have h1 : ∀ n : ℕ, ∃ M : ℕ → ℝ, ∀ z ∈ (Set.univ.pi fun _ : Fin n => (Set.Icc (m / 2) (2 * Y) ×ˢ (Metric.closedBall (0 : Graf.V2) (4 * Y) ×ˢ ({0} : Set Graf.V2)) : Set Pt)) ×ˢ Set.Icc (-1 : ℝ) 1, DB M (driftMap n) z := fun n => by
    refine exists_DB_of_compact (U := {z : (Fin n → Pt) × ℝ | ∀ c, 0 < (z.1 c).1}) ?_ ?_ ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)
    · intro z hz
      refine (contDiffAt_pi.2 fun c => ?_).contDiffWithinAt
      have a1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : (Fin n → Pt) × ℝ => (z.1 c).1) := by fun_prop
      have a2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : (Fin n → Pt) × ℝ => (z.1 c).2.1) := by fun_prop
      have a3 : ContDiff ℝ (⊤ : ℕ∞) (fun z : (Fin n → Pt) × ℝ => (z.1 c).2.2) := by fun_prop
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (Fin n → Pt) × ℝ => (z.1 c).1⁻¹) z := a1.contDiffAt.inv (ne_of_gt (hz c))
      have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (Fin n → Pt) × ℝ => z.2 • ((z.1 c).1⁻¹ • (z.1 c).2.1)) z := contDiffAt_snd.smul (h2.smul a2.contDiffAt)
      exact a1.contDiffAt.prodMk (a2.contDiffAt.prodMk (a3.contDiffAt.add h3))
    · exact (isCompact_univ_pi fun _ => isCompact_Icc.prod ((isCompact_closedBall _ _).prod isCompact_singleton)).prod isCompact_Icc
    · rintro z ⟨hz, -⟩ c
      have := (hz c (Set.mem_univ c)).1.1
      linarith
  choose M hM using h1
  refine ⟨fun N => ∑ n ∈ Finset.range (⌊4 * Y / m⌋₊ + 1), |M n N|, fun n l s hn hl hs => ?_⟩
  have h2 : DB (M n) (driftMap n) (l, s) := hM n (l, s) ⟨fun c _ => ⟨⟨(hl c).1, (hl c).2.1⟩, by simpa using (hl c).2.2.1, (hl c).2.2.2⟩, abs_le.1 hs⟩
  exact h2.mono fun N => (le_abs_self _).trans (Finset.single_le_sum (f := fun n => |M n N|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))

/-- **The difference of the values at moved positions** has derivatives of the order of the time in units of the scale. -/
theorem exists_flow_DB (hm : 0 < m) (hY : m ≤ Y) (M : ℕ → ℝ) : ∃ M' : ℕ → ℝ, ∀ (n : ℕ) (F : (Fin n → Pt) → ℂ) (L τ : ℝ) (l : Fin n → Pt), 1 ≤ L → |τ| ≤ 1 → Room m Y (1 / 6) l →
    (∀ l', Room m Y (1 / 6) l' → DB M (fun u => F (movePts L l' u)) 0) → DB (fun N => 1 / L * M' N) (fun u => F (flowPt τ (movePts L l u)) - F (movePts L l u)) 0 := by
  obtain ⟨W, hW⟩ := exists_drift_DB (m := m) (Y := Y) hm
  let W' : ℕ → ℝ := fun N => W N + if N = 0 then W 0 else 0
  refine ⟨fun N => compB M W' (N + 1), fun n F L τ l hL hτ hl hF => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hadm := hl.adm hm hY
  let H : (Fin n → Pt) × ℝ → ℂ := fun z => F (flowPt (L * z.2) (movePts L l z.1))
  let lb : Fin n → Pt := fun c => ((l c).1, (l c).2.1, 0)
  have key : ∀ s ∈ Set.uIcc 0 (τ / L), DB (compB M W') H (0, s) := fun s hs => by
    have hs1 : |s| ≤ 1 := by
      have h1 : |s| ≤ |τ / L| := by simpa using Set.abs_sub_left_of_mem_uIcc hs
      refine h1.trans ?_
      rw [abs_div, abs_of_pos hL0, div_le_one hL0]
      exact hτ.trans hL
    have h1 : DB W (driftMap n) (lb, s) := hW n lb s (hl.n_le hm hY) (fun c => ⟨(hadm.1 c).1.le, hadm.le hm c, by have := (hadm.1 c).2; have := hadm.le hm c; simp only [lb]; linarith, rfl⟩) hs1
    have h2 : DB W (fun z : (Fin n → Pt) × ℝ => driftMap n ((lb, 0) + z)) (0, s) := DB.shift (by simpa using h1)
    have h3 : DB W' (fun z : (Fin n → Pt) × ℝ => driftMap n ((lb, 0) + z) + -driftMap n (lb, s)) (0, s) := by
      refine h2.add ((DB.const (-driftMap n (lb, s)) ((0 : Fin n → Pt), s)).mono fun N => ?_)
      split_ifs
      · rw [norm_neg]; exact h1.val
      · exact le_rfl
    have h4 : driftMap n ((lb, 0) + ((0 : Fin n → Pt), s)) + -driftMap n (lb, s) = 0 := by simp
    have h5 := DB.comp (g := fun u => F (movePts L (flowPt (L * s) l) u)) (f := fun z : (Fin n → Pt) × ℝ => driftMap n ((lb, 0) + z) + -driftMap n (lb, s)) (x := ((0 : Fin n → Pt), s))
      (by rw [h4]; exact hF _ (hl.flow _)) h3
    refine h5.congr (Eventually.of_forall fun z => ?_)
    refine congrArg F (funext fun c => ?_)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [flowPt, movePts, driftMap, lb]
    · simp [flowPt, movePts, driftMap, lb]
    · simp only [flowPt, movePts, driftMap, lb, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.neg_apply, Prod.snd_neg, zero_add, div_eq_mul_inv]
      module
  have h6 := DB.param_sub key
  have h7 : |τ / L| ≤ 1 / L := by rw [abs_div, abs_of_pos hL0]; gcongr
  refine (h6.congr (Eventually.of_forall fun u => ?_)).mono fun N => ?_
  · simp only [H, mul_div_cancel₀ τ hL0.ne', mul_zero, flowPt_zero]
  · rw [mul_comm (1 / L)]
    exact mul_le_mul_of_nonneg_left h7 ((key 0 Set.left_mem_uIcc).nonneg _)

theorem MergedPts.flow {n' : ℕ} {π : Fin n → Fin n'} (hπ : Function.Surjective π) {l : Fin n → Pt} {l' : Fin n' → Pt} (hM : MergedPts π l l') (hl : ∀ c, 0 < (l c).1) (τ : ℝ) : MergedPts π (flowPt τ l) (flowPt τ l') := fun j => by
  obtain ⟨h1, h2, h3⟩ := hM j
  have h4 : 0 < (l' j).1 := by
    obtain ⟨c, rfl⟩ := hπ j
    rw [h1]
    exact Finset.sum_pos (fun c _ => hl c) ⟨c, by simp⟩
  have e : ∀ (E : ℝ) (p x : Graf.V2), 0 < E → E • (x + (τ / E) • p) = E • x + τ • p := fun E p x hE => by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hE.ne']
  refine ⟨h1, h2, ?_⟩
  simp only [flowPt]
  rw [e _ _ _ h4, h3, h2, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => (e _ _ _ (hl c)).symm

theorem continuousAt_flowPt (τ : ℝ) {l : Fin n → Pt} (hl : ∀ c, 0 < (l c).1) : ContinuousAt (flowPt τ) l := by
  refine continuousAt_pi.2 fun c => ?_
  have a1 : Continuous (fun l : Fin n → Pt => (l c).1) := by fun_prop
  have a2 : Continuous (fun l : Fin n → Pt => (l c).2.1) := by fun_prop
  have a3 : Continuous (fun l : Fin n → Pt => (l c).2.2) := by fun_prop
  have h1 : ContinuousAt (fun l : Fin n → Pt => τ / (l c).1) l := continuousAt_const.div a1.continuousAt (ne_of_gt (hl c))
  have h2 : ContinuousAt (fun l : Fin n → Pt => (τ / (l c).1) • (l c).2.1) l := h1.smul a2.continuousAt
  exact a1.continuousAt.prodMk (a2.continuousAt.prodMk (a3.continuousAt.add h2))

end

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ}

/-- The difference of the symbol at moved positions and the symbol. -/
noncomputable def Cut.stepSym (Z : Cut) (L τ : ℝ) (I : Idx) : Sym I I.split := fun w x n o t l => (Z.splitSym L I).flow τ w x n o t l - Z.splitSym L I w x n o t l

section
variable {L τ : ℝ} {I : Idx} {n : ℕ} {w : I.W} {x : I.split.W} {o : Fin n → I.ι w} {t : Fin n → I.split.ι x} {l : Fin n → Pt}

theorem splitSym_near (h : FarH Z P.m P.Y c C) (hL : 0 < L) (hl : Room P.m P.Y (1 / 6) l) (h0 : ∃ᶠ l' in nhds l, Z.splitSym L I w x n o t l' ≠ 0) (i : Fin n) : ‖L⁻¹ • (l i).2.2 - ptZ (x.2.2 (t i))‖ ≤ C + 2 :=
  (h.near_closure hL (hl.adm P.m_pos P.Y_large) (h0.mono fun _ h' => sv_ne h')).2.2 i

theorem splitSym_sep (h : FarH Z P.m P.Y c C) (hL : 0 < L) (hl : Room P.m P.Y (1 / 6) l) (h0 : Z.splitSym L I w x n o t l ≠ 0) (i j : Fin n) (hij : ¬(o i = o j ↔ t i = t j)) : c * L ≤ ‖(l i).2.2 - (l j).2.2‖ := by
  have h2 := h.near hL (hl.adm P.m_pos P.Y_large) (sv_ne h0)
  rw [(lab_of_ne h0).iff_eq] at hij
  have h3 : t i ≠ t j := fun e => hij ⟨fun _ => e, fun _ => congrArg Sigma.fst e⟩
  have h4 : (t i).1 = (t j).1 := by_contra fun e => hij ⟨fun e' => absurd e' e, fun e' => absurd (congrArg Sigma.fst e') e⟩
  exact h2.2.1 i j h4 h3

theorem Room.norm_flow (hl : Room P.m P.Y (1 / 6) l) (hτ : |τ| ≤ 1) (i j : Fin n) : ‖((flowPt τ l) i).2.2 - ((flowPt τ l) j).2.2‖ ≤ ‖(l i).2.2 - (l j).2.2‖ + 4 := by
  have h1 := hl.norm_step P.m_pos hτ i
  have h2 := hl.norm_step P.m_pos hτ j
  have h3 : ‖(τ / (l i).1) • (l i).2.1 - (τ / (l j).1) • (l j).2.1‖ ≤ 4 := (norm_sub_le _ _).trans (by linarith)
  have e : ((flowPt τ l) i).2.2 - ((flowPt τ l) j).2.2 = ((l i).2.2 - (l j).2.2) + ((τ / (l i).1) • (l i).2.1 - (τ / (l j).1) • (l j).2.1) := by simp only [flowPt]; abel
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

theorem flow_near (h : FarH Z P.m P.Y c C) (hL1 : 1 ≤ L) (hτ : |τ| ≤ 1) (hl : Room P.m P.Y (1 / 6) l) (h0 : ∃ᶠ l' in nhds l, Z.splitSym L I w x n o t (flowPt τ l') ≠ 0) (i : Fin n) :
    ‖L⁻¹ • (l i).2.2 - ptZ (x.2.2 (t i))‖ ≤ C + 4 := by
  have hL0 : 0 < L := one_pos.trans_le hL1
  have h1 := splitSym_near h hL0 (hl.flow τ) ((continuousAt_flowPt τ (hl.pos P.m_pos)).frequently h0) i
  have h2 := hl.norm_step P.m_pos hτ i
  have h3 : ‖L⁻¹ • ((τ / (l i).1) • (l i).2.1)‖ ≤ 2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hL0.le, inv_mul_le_iff₀ hL0]
    linarith
  have e : L⁻¹ • (l i).2.2 - ptZ (x.2.2 (t i)) = (L⁻¹ • ((flowPt τ l) i).2.2 - ptZ (x.2.2 (t i))) - L⁻¹ • ((τ / (l i).1) • (l i).2.1) := by
    simp only [flowPt]; module
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith)

theorem flow_sep (h : FarH Z P.m P.Y c C) (hε : P.ε₂ ≤ c / 8) (hL0 : 0 < L) (hcL : 8 ≤ c * L) (hτ : |τ| ≤ 1) (hl : Room P.m P.Y (1 / 6) l) (h0 : Z.splitSym L I w x n o t (flowPt τ l) ≠ 0) (i j : Fin n)
    (hij : ¬(o i = o j ↔ t i = t j)) : P.ε₂ * L ≤ ‖(l i).2.2 - (l j).2.2‖ := by
  have h1 := splitSym_sep h hL0 (hl.flow τ) h0 i j hij
  have h2 := hl.norm_flow hτ i j
  have h3 : P.ε₂ * L ≤ c / 8 * L := mul_le_mul_of_nonneg_right hε hL0.le
  linarith

theorem flow_merge (h : FarH Z P.m P.Y c C) (hε : P.ε₂ ≤ c / 8) (hL0 : 0 < L) (hcL : 8 ≤ c * L) (hτ : |τ| ≤ 1) {n' : ℕ} {π : Fin n → Fin n'} (o : Fin n' → I.ι w) (t : Fin n' → I.split.ι x) {l' : Fin n' → Pt}
    (hπ : Function.Surjective π) (hM : MergedPts π l l') (hl : Room P.m P.Y (1 / 6) l) (hd : ∀ c₁ c₂, π c₁ = π c₂ → ‖(l c₁).2.2 - (l c₂).2.2‖ ≤ P.ε₀ * L) :
    Z.splitSym L I w x n (o ∘ π) (t ∘ π) (flowPt τ l) = Z.splitSym L I w x n' o t (flowPt τ l') := by
  refine splitSym_merge h hL0 o t hπ (hM.flow hπ (hl.pos P.m_pos) τ) (hl.flow τ) fun c₁ c₂ e => ?_
  have h1 := hl.norm_flow hτ c₁ c₂
  have h2 := hd c₁ c₂ e
  have h3 : P.ε₀ * L ≤ c / 32 * L := mul_le_mul_of_nonneg_right (by linarith [P.ε₀_small]) hL0.le
  linarith

theorem stepSym_ne (h0 : Z.stepSym L τ I w x n o t l ≠ 0) : Z.splitSym L I w x n o t (flowPt τ l) ≠ 0 ∨ Z.splitSym L I w x n o t l ≠ 0 := by
  by_contra! h1
  refine h0 ?_
  unfold Cut.stepSym
  rw [show (Z.splitSym L I).flow τ w x n o t l = 0 from h1.1, h1.2, sub_zero]

end

/-- The bounds of the symbol at moved positions. -/
theorem exists_step_DB (h : FarH Z P.m P.Y c C) : ∃ M : ℕ → ℝ, ∀ (L τ : ℝ) (I : Idx) w x n o t l, 1 ≤ L → |τ| ≤ 1 → Room P.m P.Y (1 / 6) l →
    DB (fun N => 1 / L * M N) (fun u => Z.stepSym L τ I w x n o t (movePts L l u)) 0 ∧ DB M (fun u => (Z.splitSym L I).flow τ w x n o t (movePts L l u)) 0 := by
  obtain ⟨M₁, hM₁⟩ := exists_splitSym_DB h
  obtain ⟨M₂, hM₂⟩ := exists_flow_DB P.m_pos P.Y_large M₁
  refine ⟨fun N => |M₂ N| + |M₁ N|, fun L τ I w x n o t l hL hτ hl => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have h1 : 1 / L ≤ 1 := (div_le_one hL0).2 hL
  have h1' : 0 ≤ 1 / L := by positivity
  have hS : ∀ l', Room P.m P.Y (1 / 6) l' → DB M₁ (fun u => Z.splitSym L I w x n o t (movePts L l' u)) 0 := fun l' hl' => hM₁ L L I w x n o t l' hL0 le_rfl hl'
  have h2 := hM₂ n (Z.splitSym L I w x n o t) L τ l hL hτ hl hS
  constructor
  · exact h2.mono fun N => mul_le_mul_of_nonneg_left (by linarith [le_abs_self (M₂ N), abs_nonneg (M₁ N)]) h1'
  · refine ((h2.add (hS l hl)).congr (Eventually.of_forall fun u => ?_)).mono fun N => add_le_add ((mul_le_mul_of_nonneg_left (le_abs_self _) h1').trans (mul_le_of_le_one_left (abs_nonneg _) h1)) (le_abs_self _)
    exact (sub_add_cancel _ _).symm

/-- **The symbol at moved positions** is a symbol of amplitude one. -/
theorem flow_like (h : FarH Z P.m P.Y c C) (hε : P.ε₂ ≤ c / 8) {M : ℕ → ℝ} {L τ : ℝ} (I : Idx) (hL1 : 1 ≤ L) (hcL : 8 ≤ c * L) (hτ : |τ| ≤ 1)
    (hF : ∀ w x n o t l, Room P.m P.Y (1 / 6) l → DB M (fun u => (Z.splitSym L I).flow τ w x n o t (movePts L l u)) 0) : SplitLike P L L M 1 (⌈C⌉₊ + 4) ((Z.splitSym L I).flow τ) where
  amp := zero_le_one
  lab _ _ _ _ _ _ h0 := lab_of_ne h0
  perm w z n π o t l := splitSym_perm (one_pos.trans_le hL1) w z n π o t (flowPt τ l)
  smooth w x n o t l hl := contDiffAt_of_movePts (one_pos.trans_le hL1).ne' (hF w x n o t l hl).1
  bound N w x n o t l hl := by rw [one_mul]; exact (hF w x n o t l hl).2 N
  near w x n o t l hl h0 i := (flow_near h hL1 hτ hl h0 i).trans (by push_cast; linarith [Nat.le_ceil C])
  merge w z n n' π o t l l' hπ hM hl hd := flow_merge h hε (one_pos.trans_le hL1) hcL hτ o t hπ hM hl hd
  sep w z n o t l hl h0 i j hij := flow_sep h hε (one_pos.trans_le hL1) hcL hτ hl h0 i j hij

/-- **The difference** is a symbol of amplitude `1 / L`. -/
theorem step_like (h : FarH Z P.m P.Y c C) (hε : P.ε₂ ≤ c / 8) {M : ℕ → ℝ} {L τ : ℝ} (I : Idx) (hL1 : 1 ≤ L) (hcL : 8 ≤ c * L) (hτ : |τ| ≤ 1)
    (hD : ∀ w x n o t l, Room P.m P.Y (1 / 6) l → DB (fun N => 1 / L * M N) (fun u => Z.stepSym L τ I w x n o t (movePts L l u)) 0) : SplitLike P L L M (1 / L) (⌈C⌉₊ + 4) (Z.stepSym L τ I) where
  amp := one_div_nonneg.2 (zero_le_one.trans hL1)
  lab _ _ _ _ _ _ h0 := (stepSym_ne h0).elim lab_of_ne lab_of_ne
  perm w z n π o t l := congrArg₂ (· - ·) (splitSym_perm (one_pos.trans_le hL1) w z n π o t (flowPt τ l)) (splitSym_perm (one_pos.trans_le hL1) w z n π o t l)
  smooth w x n o t l hl := contDiffAt_of_movePts (one_pos.trans_le hL1).ne' (hD w x n o t l hl).1
  bound N w x n o t l hl := (hD w x n o t l hl).2 N
  near w x n o t l hl h0 i := by
    have hC : C + 4 ≤ ((⌈C⌉₊ + 4 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil C]
    rcases frequently_or_distrib.1 (h0.mono fun l' h' => stepSym_ne h') with h1 | h1
    · exact (flow_near h hL1 hτ hl h1 i).trans hC
    · exact (splitSym_near h (one_pos.trans_le hL1) hl h1 i).trans (by linarith)
  merge w z n n' π o t l l' hπ hM hl hd := by
    refine congrArg₂ (· - ·) (flow_merge h hε (one_pos.trans_le hL1) hcL hτ o t hπ hM hl hd) (splitSym_merge h (one_pos.trans_le hL1) o t hπ hM hl fun c₁ c₂ e => (hd c₁ c₂ e).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith [P.ε₀_small, P.ε₀_pos, h.c_pos]) (zero_le_one.trans hL1)
  sep w z n o t l hl h0 i j hij := by
    rcases stepSym_ne h0 with h1 | h1
    · exact flow_sep h hε (one_pos.trans_le hL1) hcL hτ hl h1 i j hij
    · exact (mul_le_mul_of_nonneg_right (by linarith [h.c_pos]) (zero_le_one.trans hL1)).trans (splitSym_sep h (one_pos.trans_le hL1) hl h1 i j hij)

end

end IsingCompleteness
