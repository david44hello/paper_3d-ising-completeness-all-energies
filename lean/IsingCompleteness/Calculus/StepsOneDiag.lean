-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneTot

/-!
# Symbols on the diagonal that depend on energies and momenta only

`diag_sym`: they are symbols, with constants that do not depend on the family of spaces. `blkP_diag`: their blocks are diagonal matrices of functions. `Gf_totals`: the function of the total energies and momenta in the statement of `opCut_one` is the transform `Gf`.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsOne
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter LimB Steps

section flat
variable {P : CalcParam} {n : ℕ}

/-- There are at most `n₀` points in the domain of the symbols. -/
theorem room_card {l : Fin n → Pt} (h : Room P.m P.Y (1 / 6) l) : n ≤ P.n₀ := by
  have hm := P.m_pos
  have hY := Steps.Y_pos P
  have h1 : (n : ℝ) * (5 / 6 * P.m) ≤ ∑ c, (l c).1 := by
    calc (n : ℝ) * (5 / 6 * P.m) = ∑ _c : Fin n, 5 / 6 * P.m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun c _ => by linarith [(h.1 c).1]
  have h2 := h.2
  have h3 : 2 * P.Y / P.m ≤ P.n₀ := Nat.le_ceil _
  rw [div_le_iff₀ hm] at h3
  by_contra hc
  push Not at hc
  have h4 : (P.n₀ : ℝ) ≤ n := by exact_mod_cast hc.le
  have h5 := mul_le_mul_of_nonneg_right h4 hm.le
  nlinarith

/-- A function that depends on energies and momenta only. -/
def Flt (F : (Fin n → Pt) → ℂ) : Prop := ∀ l l' : Fin n → Pt, (∀ i, (l i).1 = (l' i).1) → (∀ i, (l i).2.1 = (l' i).2.1) → F l = F l'

theorem symDeriv_flat {F : (Fin n → Pt) → ℂ} (hF : Flt F) (L : ℝ) (N : ℕ) (l : Fin n → Pt) : symDeriv L N F l = ‖iteratedFDeriv ℝ N F fun i => ((l i).1, (l i).2.1, 0)‖ := by
  have e : (fun u => F (movePts L l u)) = fun u => F ((fun i => ((l i).1, (l i).2.1, 0)) + u) := funext fun u => hF _ _ (fun i => rfl) fun i => rfl
  unfold symDeriv
  rw [e, iteratedFDeriv_comp_add_left, add_zero]

/-- The derivatives of finitely many such functions are bounded on the domain of the symbols, uniformly in the scale. -/
theorem flat_bound {J : Type} [Finite J] {F : J → (Fin n → Pt) → ℂ} (hs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) (hF : ∀ j, Flt (F j)) : ∃ B : ℕ → ℝ, (∀ N, 0 ≤ B N) ∧ ∀ N j L l, Room P.m P.Y (1 / 6) l → symDeriv L N (F j) l ≤ B N := by
  have hY := Steps.Y_pos P
  have h : ∀ (N : ℕ) (j : J), ∃ G : ℝ, 0 ≤ G ∧ ∀ L l, Room P.m P.Y (1 / 6) l → symDeriv L N (F j) l ≤ G := fun N j => by
    obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : Fin n → Pt) (2 * P.Y)).exists_bound_of_continuousOn ((hs j).continuous_iteratedFDeriv (m := N) (by exact_mod_cast le_top)).continuousOn
    refine ⟨max G 0, le_max_right _ _, fun L l hl => ?_⟩
    rw [symDeriv_flat (hF j)]
    refine (hG _ ?_).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    obtain ⟨h1, h2⟩ := Blk.room_bound hl i
    exact norm_prod_le_iff.2 ⟨h1, norm_prod_le_iff.2 ⟨h2, by rw [norm_zero]; positivity⟩⟩
  choose G hG0 hG using h
  cases nonempty_fintype J
  exact ⟨fun N => ∑ j, G N j, fun N => Finset.sum_nonneg fun j _ => hG0 N j, fun N j L l hl => (hG N j L l hl).trans (Finset.single_le_sum (f := fun j => G N j) (fun j _ => hG0 N j) (Finset.mem_univ j))⟩

theorem symDeriv_zero (L : ℝ) (N : ℕ) (l : Fin n → Pt) {F : (Fin n → Pt) → ℂ} (h : ∀ l, F l = 0) : symDeriv L N F l = 0 := by
  have e : F = fun _ => 0 := funext h
  unfold symDeriv; rw [e]; simp

end flat

section diag
variable {I : Idx} (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ)

open Classical in
theorem diag_same (w : I.W) (n : ℕ) (o t : Fin n → I.ι w) (l : Fin n → Pt) : Sym.diag f w w n o t l = if o = t ∧ Function.Surjective o then f w n o l else 0 := by
  unfold Sym.diag
  rw [dite_eq_left rfl]

theorem diag_other {w z : I.W} (h : w ≠ z) (n : ℕ) (o : Fin n → I.ι w) (t : Fin n → I.ι z) (l : Fin n → Pt) : Sym.diag f w z n o t l = 0 := by
  unfold Sym.diag
  rw [dite_eq_right h]

/-- **Functions of energies and momenta on the diagonal are symbols.** The functions come from finite sets `J n`. -/
theorem diag_sym (P : CalcParam) {J : ℕ → Type} [∀ n, Finite (J n)] (F : ∀ n, J n → (Fin n → Pt) → ℂ) (hs : ∀ n j, ContDiff ℝ (⊤ : ℕ∞) (F n j)) (hF : ∀ n j, Flt (F n j)) : ∃ K : ℕ → ℝ, ∀ L ≥ 1, ∀ (I : Idx) (idx : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → J n),
    (∀ w n (π : Equiv.Perm (Fin n)) o l, F n (idx w n (o ∘ π)) (l ∘ π) = F n (idx w n o) l) → (∀ w n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) l l', Function.Surjective π → MergedPts π l l' → F n (idx w n (o ∘ π)) l = F n' (idx w n' o) l') →
      IsSym P K L 1 (Sym.diag fun w n o l => F n (idx w n o) l) := by
  classical
  choose B hB0 hB using fun n => flat_bound (P := P) (hs n) (hF n)
  have hS : ∀ N, 0 ≤ ∑ n ∈ Finset.range (P.n₀ + 1), B n N := fun N => Finset.sum_nonneg fun n _ => hB0 n N
  refine ⟨fun N => ∑ n ∈ Finset.range (P.n₀ + 1), B n N, fun L hL I idx hperm hmerge => ?_⟩
  set f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ := fun w n o l => F n (idx w n o) l with hf
  have hL0 : 0 < L := by linarith
  have hup : ∀ (N n : ℕ) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → B n N ≤ (∑ n ∈ Finset.range (P.n₀ + 1), B n N) * 1 * L ^ (P.δ * N) := fun N n l hl => by
    rw [mul_one]
    refine (Finset.single_le_sum (f := fun n => B n N) (fun n _ => hB0 n N) (Finset.mem_range.2 (Nat.lt_succ_of_le (room_card hl)))).trans (le_mul_of_one_le_right (hS N) ?_)
    exact Real.one_le_rpow hL (by have := P.δ_pos; positivity)
  have hdd : ∀ (N : ℕ) (w : I.W) (n : ℕ) (o : Fin n → I.ι w) l, Room P.m P.Y (1 / 6) l → symDeriv L N (Sym.diag f w w n o o) l ≤ B n N := fun N w n o l hl => by
    by_cases hs : Function.Surjective o
    · have e : Sym.diag f w w n o o = F n (idx w n o) := funext fun l => by rw [diag_same, ite_eq_left ⟨rfl, hs⟩]
      rw [e]; exact hB n N _ L l hl
    · rw [symDeriv_zero L N l fun l => by rw [diag_same, ite_eq_right fun h => hs h.2]]; exact hB0 n N
  have hsj : ∀ {n n' : ℕ} {w : I.W} (π : Fin n → Fin n') (_ : Function.Surjective π) (o t : Fin n' → I.ι w), (o ∘ π = t ∘ π ∧ Function.Surjective (o ∘ π)) ↔ (o = t ∧ Function.Surjective o) := fun π hπ o t =>
    ⟨fun h => ⟨hπ.injective_comp_right h.1, h.2.of_comp⟩, fun h => ⟨by rw [h.1], h.2.comp hπ⟩⟩
  refine ⟨hL0, zero_le_one, fun w z n π o t l => ?_, fun w z n o t => ?_, fun N w n o l hl s => ?_, fun N z n t l hl s => ?_, fun w z n n' π o t l l' hπ hl hr hd => ?_, fun w z n o t l h => ?_, fun w z n o t l hr h c c' hc => ?_⟩
  · by_cases hw : w = z
    · subst hw
      rw [diag_same, diag_same]
      by_cases h : o = t ∧ Function.Surjective o
      · rw [ite_eq_left h, ite_eq_left ((hsj π π.surjective o t).2 h)]; exact hperm w n π o l
      · rw [ite_eq_right h, ite_eq_right fun h' => h ((hsj π π.surjective o t).1 h')]
    · rw [diag_other f hw, diag_other f hw]
  · by_cases hw : w = z
    · subst hw
      by_cases h : o = t ∧ Function.Surjective o
      · have e : Sym.diag f w w n o t = F n (idx w n o) := funext fun l => by rw [diag_same, ite_eq_left h]
        rw [e]; exact (hs n _).contDiffOn
      · have e : Sym.diag f w w n o t = fun _ => 0 := funext fun l => by rw [diag_same, ite_eq_right h]
        rw [e]; exact contDiffOn_const
    · have e : Sym.diag f w z n o t = fun _ => 0 := funext fun l => diag_other f hw n o t l
      rw [e]; exact contDiffOn_const
  · refine le_trans ?_ (hup N n l hl)
    have h1 : ∀ z, z ≠ w → ∑ t, symDeriv L N (Sym.diag f w z n o t) l = 0 := fun z hz => Finset.sum_eq_zero fun t _ => symDeriv_zero L N l fun l => diag_other f hz.symm n o t l
    by_cases hw : w ∈ s
    · rw [Finset.sum_eq_single_of_mem w hw fun z _ hz => h1 z hz, Finset.sum_eq_single_of_mem o (Finset.mem_univ o) fun t _ ht => symDeriv_zero L N l fun l => by rw [diag_same, ite_eq_right fun h => ht h.1.symm]]
      exact hdd N w n o l hl
    · refine (le_of_eq (Finset.sum_eq_zero fun z hz => h1 z fun e => hw (by rw [← e]; exact hz))).trans (hB0 n N)
  · refine le_trans ?_ (hup N n l hl)
    have h1 : ∀ w, w ≠ z → ∑ o, symDeriv L N (Sym.diag f w z n o t) l = 0 := fun w hw => Finset.sum_eq_zero fun o _ => symDeriv_zero L N l fun l => diag_other f hw n o t l
    by_cases hz : z ∈ s
    · rw [Finset.sum_eq_single_of_mem z hz fun w _ hw => h1 w hw, Finset.sum_eq_single_of_mem t (Finset.mem_univ t) fun o _ ho => symDeriv_zero L N l fun l => by rw [diag_same, ite_eq_right fun h => ho h.1]]
      exact hdd N z n t l hl
    · refine (le_of_eq (Finset.sum_eq_zero fun w hw => h1 w fun e => hz (by rw [← e]; exact hw))).trans (hB0 n N)
  · by_cases hw : w = z
    · subst hw
      rw [diag_same, diag_same]
      by_cases h : o = t ∧ Function.Surjective o
      · rw [ite_eq_left h, ite_eq_left ((hsj π hπ o t).2 h)]; exact hmerge w n n' π o l l' hπ hl
      · rw [ite_eq_right h, ite_eq_right fun h' => h ((hsj π hπ o t).1 h')]
    · rw [diag_other f hw, diag_other f hw]
  · by_cases hw : w = z
    · subst hw
      rw [diag_same] at h
      have h1 : o = t ∧ Function.Surjective o := by by_contra hc; exact h (ite_eq_right hc)
      exact ⟨h1.2, h1.1 ▸ h1.2⟩
    · exact absurd (diag_other f hw n o t l) h
  · exfalso
    by_cases hw : w = z
    · subst hw
      rw [diag_same] at h
      have h1 : o = t ∧ Function.Surjective o := by by_contra hc'; exact h (ite_eq_right hc')
      exact hc (by rw [h1.1])
    · exact h (diag_other f hw n o t l)

end diag

section blocks
variable {S : ScalingSequence} {T : ScalingLimit S} {P : CalcParam} (𝒟 : OpData P)

/-- **The block of a function on the diagonal.** -/
theorem blkP_diag {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {n : ℕ} {f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ} (hf : ∀ w o, Flt (f w n o)) {K K' : ℕ → ℝ} {L A A' : ℝ} (hL : 1 ≤ L) (hS : IsSym P K L A (Sym.diag f))
    (hB : IsBlk P K' L A' (fun x : NIx 𝒯 𝒩 n => nbase x) (fun x : NIx 𝒯 𝒩 n => nbase x) (dg fun (x : NIx 𝒯 𝒩 n) l => cutC 𝒟 n l * f x.1 n x.2.fac l)) (y : Pl T (NIx 𝒯 𝒩 n) n) :
    blkP 𝒟 L 𝒩 𝒩 (Sym.diag f) n y = full 𝒩 n (blkD T (fun x : NIx 𝒯 𝒩 n => nbase x) L (dg fun (x : NIx 𝒯 𝒩 n) l => cutC 𝒟 n l * f x.1 n x.2.fac l) y) := by
  classical
  obtain ⟨K₂, hK₂⟩ := exists_isBlk 𝒟 K n
  have hF := hK₂ L A 𝒯 I I 𝒩 𝒩 (Sym.diag f) n hL le_rfl hS
  have h0 : ∀ x x' : NIx 𝒯 𝒩 n, x ≠ x' → blkF 𝒟 L (Sym.diag f) x x' = 0 := fun x x' hx => by
    by_cases hi : ids x.2 = ids x'.2
    · rw [blkF_eq_blk 𝒟 hi]
      funext l
      rw [blk_eq]
      have h1 : Sym.diag f x.1 x'.1 n x.2.fac x'.2.fac (cfg L (nbase x) l) = 0 := by
        obtain ⟨w, p⟩ := x
        obtain ⟨w', p'⟩ := x'
        by_cases hw : w = w'
        · subst hw
          rw [diag_same]
          exact ite_eq_right fun h => hx (congrArg (Sigma.mk w) (names_ext h.1 hi))
        · exact diag_other f hw n _ _ _
      rw [h1, mul_zero]; rfl
    · rw [blkF_eq_zero 𝒟 hi]; rfl
  refine lp.ext (funext fun x => ?_)
  have h1 : (blkP 𝒟 L 𝒩 𝒩 (Sym.diag f) n y) x = T.quant (nbase x) L (blkF 𝒟 L (Sym.diag f) x x) (y x) := blk_diag hL hF h0 y x
  have h2 : (blkD T (fun x : NIx 𝒯 𝒩 n => nbase x) L (dg fun (x : NIx 𝒯 𝒩 n) l => cutC 𝒟 n l * f x.1 n x.2.fac l) y) x = T.quant (nbase x) L (fun l => cutC 𝒟 n l * f x.1 n x.2.fac l) (y x) :=
    (blk_diag hL hB (fun w w' hw => dg_ne _ hw) y x).trans (congrArg (fun F => T.quant (nbase x) L F (y x)) (dg_self (fun (x : NIx 𝒯 𝒩 n) l => cutC 𝒟 n l * f x.1 n x.2.fac l) x))
  rw [h1, full_apply, h2]
  by_cases hs : Function.Surjective x.2.fac
  · rw [ite_eq_left hs]
    congr 2
    rw [blkF_eq_blk 𝒟 rfl]
    funext l
    rw [blk_eq, diag_same, ite_eq_left ⟨rfl, hs⟩, hf x.1 x.2.fac (cfg L (nbase x) l) l (fun _ => rfl) fun _ => rfl]
    rfl
  · rw [ite_eq_right hs]
    have e : blkF 𝒟 L (Sym.diag f) x x = fun _ => 0 := by
      rw [blkF_eq_blk 𝒟 rfl]
      funext l
      rw [blk_eq, diag_same, ite_eq_right fun h => hs h.2, mul_zero]
    rw [e, quant_zero]; rfl

/-- The diagonal matrices of the cutoffs and of the functions of the totals are blocks, with constants that do not depend on the base points. -/
theorem tot_isBlk {k : ℕ} (h : 𝓢(Fin k → Vec3, ℂ)) (n₀ : ℕ) : ∃ K : ℕ → ℝ, ∀ n ≤ n₀, ∀ L ≥ 1, ∀ (W : Type) (z : W → Fin n → Plane), IsBlk P K L 1 z z (dg fun _ : W => cutC 𝒟 n) ∧ ∀ m : W → Fin n → Fin k, IsBlk P K L 1 z z (dg fun w => tot 𝒟 h (m w)) := by
  obtain ⟨K, hK0, hKκ, hK⟩ := exists_dom 𝒟 h n₀
  refine ⟨K, fun n hn L hL W z => ?_⟩
  have hL0 : 0 < L := by linarith
  have hbd : ∀ (M : ℕ) (a : ℝ), a ≤ K M → a ≤ K M * 1 * L ^ (P.δ * M) := fun M a ha => by
    rw [mul_one]; exact ha.trans (le_mul_of_one_le_right (hK0 M) (Real.one_le_rpow hL (by have := P.δ_pos; positivity)))
  refine ⟨dg_isBlk z hL0 zero_le_one hK0 (fun _ => cutC_contDiff 𝒟) (fun w l hl => ?_) fun M w l => hbd M _ (hK n hn M l).1, fun m => dg_isBlk z hL0 zero_le_one hK0 (fun w => tot_contDiff 𝒟 h (m w)) (fun w l hl => ?_) fun M w l => hbd M _ ((hK n hn M l).2 (m w)).1⟩
  · have h1 := cutC_ne 𝒟 hl
    exact ⟨room_of_cutf 𝒟 n h1, fun i => ((𝒟.ρ_zero _ ((cutf_ne 𝒟 n h1).2 i)).2.2.2).trans hKκ⟩
  · have h1 := cutC_ne 𝒟 (left_ne_zero_of_mul hl)
    exact ⟨room_of_cutf 𝒟 n h1, fun i => ((𝒟.ρ_zero _ ((cutf_ne 𝒟 n h1).2 i)).2.2.2).trans hKκ⟩

end blocks

/-! ### Functions of the totals -/

section totals
variable {k : ℕ}

theorem coord_sum {α : Type} (s : Finset α) (x : α → Graf.V2) (i : Fin 2) : (∑ c ∈ s, x c) i = ∑ c ∈ s, x c i := map_sum (EuclideanSpace.proj i : Graf.V2 →L[ℝ] ℝ) x s

/-- The phase of a translation, as a sum over the values of `π`. -/
theorem phase_group {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (o : Fin n → κ) (l : Fin n → Pt) (m : κ → Fin k) (a : Fin k → Vec3) :
    phase l (extL (m ∘ o) a) = ∑ i, ((∑ c with o c = i, (l c).1) * (a (m i)).2.2 - (∑ c with o c = i, (l c).2.1) 0 * (a (m i)).1 - (∑ c with o c = i, (l c).2.1) 1 * (a (m i)).2.1) := by
  have h1 : ∀ i, (∑ c with o c = i, (l c).1) * (a (m i)).2.2 - (∑ c with o c = i, (l c).2.1) 0 * (a (m i)).1 - (∑ c with o c = i, (l c).2.1) 1 * (a (m i)).2.1 =
      ∑ c with o c = i, ((l c).1 * (a (m (o c))).2.2 - (l c).2.1 0 * (a (m (o c))).1 - (l c).2.1 1 * (a (m (o c))).2.1) := fun i => by
    rw [coord_sum, coord_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [(Finset.mem_filter.1 hc).2]
  simp only [h1]
  rw [Finset.sum_fiberwise]
  unfold phase
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [extL_apply]; simp

/-- **The function in the statement of `opCut_one`.** -/
theorem Gf_totals (h : 𝓢(Fin k → Vec3, ℂ)) {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (m : κ → Fin k) (o : Fin n → κ) (l : Fin n → Pt) :
    (∫ a : Fin k → Vec3, h a * Complex.exp (Complex.I * ((∑ i, ((totals o l i).1 * (a (m i)).2.2 - (totals o l i).2.1 0 * (a (m i)).1 - (totals o l i).2.1 1 * (a (m i)).2.1) : ℝ) : ℂ))) = Gf h (m ∘ o) l := by
  unfold Gf
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [phase_group o l m a]
  rfl

theorem Gf_perm (h : 𝓢(Fin k → Vec3, ℂ)) {n : ℕ} (m : Fin n → Fin k) (π : Equiv.Perm (Fin n)) (l : Fin n → Pt) : Gf h (m ∘ π) (l ∘ π) = Gf h m l := by
  have h1 : ∀ a, phase (l ∘ π) (extL (m ∘ π) a) = phase l (extL m a) := fun a => by
    unfold phase
    exact Equiv.sum_comp π fun i => ((l i).1 * (extL m a i).1.2.2 - (l i).2.1 0 * (extL m a i).1.1 - (l i).2.1 1 * (extL m a i).1.2.1 + (l i).2.2 0 * (extL m a i).2.1 + (l i).2.2 1 * (extL m a i).2.2)
  unfold Gf; simp only [h1]

theorem Gf_merge (h : 𝓢(Fin k → Vec3, ℂ)) {n n' : ℕ} (m : Fin n' → Fin k) (π : Fin n → Fin n') {l : Fin n → Pt} {l' : Fin n' → Pt} (hl : MergedPts π l l') : Gf h (m ∘ π) l = Gf h m l' := by
  have h1 : ∀ a, phase l (extL (m ∘ π) a) = phase l' (extL m a) := fun a => by
    rw [phase_group π l m a]
    unfold phase
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (hl j).1, ← (hl j).2.1, extL_apply]; simp
  unfold Gf; simp only [h1]

end totals

end StepsOne
end IsingCompleteness
