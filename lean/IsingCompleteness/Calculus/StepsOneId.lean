-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneDiag
public import IsingCompleteness.Calculus.StepsOneSum

/-!
# One cutting: the identity and functions of the totals

The two parts of `opCut_one`.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsOne
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter LimB Steps

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- The regions of `Steps.lean` and of the files `Steps*.lean`. -/
theorem state_cells {c L Y q r : ℝ} {𝒯 : Cutting} {I : Idx} {𝒩 : Lists 𝒯 I} {v : T.Fam I} (hL : 0 ≤ L) (h : IsState Em c L Y q (cellReg 𝒯 𝒩 r) v) : IsState Em c L Y q (fun w => inner 𝒯 (𝒩 w) r Set.univ) v :=
  state_mono Em h hL le_rfl le_rfl le_rfl fun _ _ hx => ⟨hx, trivial⟩

theorem reg_pt₁ (𝒟 : OpData P) {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {n : ℕ} {L r d : ℝ} (hr : 0 ≤ r) (hfit : 𝒯.Fits (𝒟.ε₁ * L) d) (w : NIx 𝒯 𝒩 n) :
    pReg w.2 r Set.univ ⊆ ptReg (fun x : NIx 𝒯 𝒩 n => nbase x) (𝒟.ε₁ * L) w := fun _ hx => hfit.small (w.2.1 _).2 (pReg_sub w.2 hr Set.univ hx)

theorem eps_le (𝒟 : OpData P) : 𝒟.ε₁ ≤ P.ε₀ := by
  have h2 := 𝒟.small
  have h3 := 𝒟.κ_pos
  have h4 := 𝒟.ε₁_pos
  have h5 : 0 < 𝒟.κ * (1 + 1 / P.m) := by have := P.m_pos; positivity
  linarith

/-- The family of the integrals of translations of the members. -/
theorem exists_totP {W : Type} {n k : ℕ} (h : 𝓢(Fin k → Vec3, ℂ)) (m : W → Fin n → Fin k) (y : Pl T W n) : ∃ x : Pl T W n, ∀ w, x w = totI T h (m w) (y w) := by
  refine ⟨⟨fun w => totI T h (m w) (y w), fam_mem (C := (∫ a, ‖h a‖) ^ 2 * ‖y‖ ^ 2) fun s => ?_⟩, fun w => rfl⟩
  refine (Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _) (totI_norm T h (m w) (y w)) 2).trans ?_
  simp only [mul_pow]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (fam_sum_sq_le y s) (sq_nonneg _)

/-- The operator of a symbol applied to a vector, as a sum over the numbers of clusters. -/
theorem opCut_parts (𝒟 : OpData P) {𝒯 : Cutting} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (hm : P.m = T.m) (hb : FrameB Em P.n₀ 𝒩) (hb' : FrameB Em P.n₀ 𝒩') {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J}
    (hL : 1 ≤ L) (hΨ : IsSym P K L A Ψ) (v : T.Fam I) : opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v = ∑ n : Fin (P.n₀ + 1), synP Em 𝒟 hm hb' (Nat.lt_succ_iff.1 n.2) (blkP 𝒟 L 𝒩 𝒩' Ψ n (anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v)) := by
  rw [opCut_eq_sum Em 𝒟 hm hb hb' hL hΨ, _root_.sum_apply]
  rfl

theorem sqrt_two_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- Sums over the numbers of clusters. -/
theorem sum_parts_le {X : Type} [SeminormedAddCommGroup X] (n₀ : ℕ) (x : Fin (n₀ + 1) → X) {B : ℝ} (h : ∀ n, ‖x n‖ ≤ B) : ‖∑ n, x n‖ ≤ (n₀ + 1) * B := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => h n).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **The identity** for one cutting. -/
theorem one_cut (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ c > 0, ∀ N : ℕ,
    ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v →
      ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩 (Sym.diag fun _ _ _ _ => 1) v - v‖ ≤ C * q * L ^ (-(N : ℝ)) := by
  obtain ⟨Co, hCo, hone⟩ := blk_one Em hIn hω hm
  refine ⟨2 * Co, by linarith, fun 𝒟 hεκ c hc N => ?_⟩
  have hY := Steps.Y_pos P
  have hε := 𝒟.ε₁_pos
  obtain ⟨K₁, hK₁⟩ := diag_sym P (J := fun _ => Unit) (fun _ _ _ => (1 : ℂ)) (fun _ _ => contDiff_const) fun _ _ _ _ _ _ => rfl
  obtain ⟨K₂, hK₂⟩ := tot_isBlk 𝒟 (0 : 𝓢(Fin 0 → Vec3, ℂ)) P.n₀
  obtain ⟨C₁, L₁, h₁⟩ := hone K₂ P.n₀ 𝒟.ε₁ 1 hε (eps_le 𝒟) (c / 2) (half_pos hc) N
  obtain ⟨L₂, hL₂, hfr⟩ := exists_frame_one Em hIn hω P.n₀ 𝒟.ε₁
  obtain ⟨C₃, hC₃, hid⟩ := id_parts Em 𝒟 hIn hω hm c hc
  set D := Real.sqrt (2 * P.n₀.factorial) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (((hid.and (ana_st Em 𝒟 hIn hω hm c hc)).and ((ev_negl (c / 2) (half_pos hc) N).and ev_margin)).and (eventually_ge_atTop (max L₁ L₂)))
  refine ⟨(P.n₀ + 1) * (2 * (|C₁| * D)) + C₃, L₀, fun L hL 𝒯 I 𝒩 q v hfit h𝒩 hv => ?_⟩
  obtain ⟨⟨⟨hid, hana⟩, ⟨hL1, hneg⟩, -, -, hs0, -, hs3⟩, hLm⟩ := hL₀ L hL
  have hLp : 0 ≤ L := by linarith
  have hb := (hfr L ((le_max_right _ _).trans hLm)).2 𝒯 I 𝒩 hfit h𝒩
  have hv' := state_cells Em hLp hv
  have hq := state_nonneg Em hv
  have hLN : 0 ≤ L ^ (-(N : ℝ)) := by positivity
  have hS : IsSym P K₁ L 1 (Sym.diag (I := I) fun _ _ _ _ => 1) := hK₁ L hL1 I (fun _ _ _ => ()) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ _ _ => rfl
  let a : ∀ n : Fin (P.n₀ + 1), Pl T (NIx 𝒯 𝒩 n) n := fun n => anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v
  let F : ∀ n : Fin (P.n₀ + 1), NIx 𝒯 𝒩 n → (Fin n → Pt) → ℂ := fun n _ l => cutC 𝒟 n l * 1
  have hB : ∀ n : Fin (P.n₀ + 1), IsBlk P K₂ L 1 (fun x : NIx 𝒯 𝒩 n => nbase x) (fun x : NIx 𝒯 𝒩 n => nbase x) (dg (F n)) := fun n => by
    have h2 := (hK₂ n (Nat.lt_succ_iff.1 n.2) L hL1 (NIx 𝒯 𝒩 n) fun x => nbase x).1
    have e : F n = fun _ => cutC 𝒟 n := funext fun _ => funext fun l => mul_one _
    rw [e]; exact h2
  have hstep : ∀ n : Fin (P.n₀ + 1), ‖synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (full 𝒩 n (blkD T (fun x : NIx 𝒯 𝒩 n => nbase x) L (dg (F n)) (a n) - a n))‖ ≤ 2 * (|C₁| * D) * q * L ^ (-(N : ℝ)) := fun n => by
    have hn := Nat.lt_succ_iff.1 n.2
    have h2 := hana 𝒯 I 𝒩 hb n hn (L ^ (1 / 3 : ℝ) / 8) q v hfit h𝒩 (by linarith) hv'
    have h3 : IsState Em (c / 2) L (21 / 20 * P.Y) (D * q) (I := Idx.pts (NIx 𝒯 𝒩 n) n) (ptReg (fun x : NIx 𝒯 𝒩 n => nbase x) (𝒟.ε₁ * L)) (a n) := state_mono Em h2 hLp le_rfl (by linarith) le_rfl fun x => reg_pt₁ 𝒟 (by linarith) hfit x
    have h4 := h₁ L ((le_max_left _ _).trans hLm) (NIx 𝒯 𝒩 n) n (fun x => nbase x) (F n) (D * q) (a n) (dg (F n)) hn (hB n) (fun x x' hx => dg_ne _ hx) (fun x => dg_self _ x) h3 fun x l hr hk => by
      change cutC 𝒟 n l * 1 = 1
      unfold cutC
      rw [cutf_one 𝒟 hr fun i => (hk i).trans (by linarith), mul_one, Complex.ofReal_one]
    have h5 : ‖blkD T (fun x : NIx 𝒯 𝒩 n => nbase x) L (dg (F n)) (a n) - a n‖ ≤ C₁ * (D * q) * L ^ (-(N : ℝ)) := h4
    calc _ ≤ 2 * (C₁ * (D * q) * L ^ (-(N : ℝ))) := (synP_norm Em 𝒟 hm hb _ _).trans (mul_le_mul sqrt_two_le ((full_norm 𝒩 n _).trans h5) (norm_nonneg _) (by norm_num))
      _ ≤ 2 * (|C₁| * (D * q) * L ^ (-(N : ℝ))) := by gcongr; exact le_abs_self _
      _ = _ := by ring
  have e : opCut Em 𝒟 𝒯 L 𝒩 𝒩 (Sym.diag fun _ _ _ _ => 1) v - v = ∑ n : Fin (P.n₀ + 1), synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (full 𝒩 n (blkD T (fun x : NIx 𝒯 𝒩 n => nbase x) L (dg (F n)) (a n) - a n)) + (sumP Em 𝒟 hm hb v - v) := by
    rw [opCut_parts Em 𝒟 hm hb hb hL1 hS v]
    unfold sumP
    rw [← add_sub_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have h2 := blkP_diag 𝒟 (T := T) (𝒩 := 𝒩) (n := (n : ℕ)) (f := fun _ _ _ _ => (1 : ℂ)) (fun _ _ _ _ _ _ => rfl) hL1 hS (hB n) (a n)
    rw [← map_add, ← map_add, sub_add_cancel]
    exact congrArg _ h2
  rw [e]
  have h6 : sml (c / 2) L ≤ L ^ (-(N : ℝ)) := le_trans (le_mul_of_one_le_left (sml_pos _ _).le (Real.one_le_rpow hL1 (by norm_num))) hneg
  calc _ ≤ (P.n₀ + 1) * (2 * (|C₁| * D) * q * L ^ (-(N : ℝ))) + C₃ * q * L ^ (-(N : ℝ)) :=
        (norm_add_le _ _).trans (add_le_add (sum_parts_le P.n₀ _ hstep) ((hid 𝒯 I 𝒩 hb q v hfit h𝒩 hv').trans (mul_le_mul_of_nonneg_left h6 (by positivity))))
    _ = _ := by ring

/-- **Functions of the total energies and momenta** for one cutting. -/
theorem tot_cut (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ c > 0, ∀ N : ℕ,
    ∀ (k : ℕ) (h : 𝓢(Fin k → Vec3, ℂ)), ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (e : ∀ w, I.ι w ≃ Fin k) (D : T.Fam I →L[ℂ] T.Fam I) (q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 →
      (∀ u w, D u w = ∫ a : Fin k → Vec3, h a • (HT.map fun i => T.U (a (e w i))) (u w)) → IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v →
        ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩 (Sym.diag fun w _ o l => ∫ a : Fin k → Vec3, h a * Complex.exp (Complex.I * ((∑ i, ((totals o l i).1 * (a (e w i)).2.2 - (totals o l i).2.1 0 * (a (e w i)).1 - (totals o l i).2.1 1 * (a (e w i)).2.1) : ℝ) : ℂ))) v - D v‖ ≤
          C * q * L ^ (-(N : ℝ)) := by
  obtain ⟨Ct, hCt, htot⟩ := tot_block Em hIn hω hm
  refine ⟨Ct, hCt, fun 𝒟 hεκ c hc N k h => ?_⟩
  have hY := Steps.Y_pos P
  obtain ⟨K₁, hK₁⟩ := diag_sym P (J := fun n => Fin n → Fin k) (fun _ m => Gf h m) (fun _ m => Gf_contDiff h m) fun _ m _ _ h1 h2 => Gf_congr h m h1 h2
  obtain ⟨K₂, hK₂⟩ := tot_isBlk 𝒟 h P.n₀
  obtain ⟨C₁, L₁, hC₁, h₁⟩ := htot 𝒟 hεκ (c / 2) (half_pos hc) N k h
  obtain ⟨L₂, hL₂, hfr⟩ := exists_frame_one Em hIn hω P.n₀ 𝒟.ε₁
  obtain ⟨C₃, hC₃, hid⟩ := id_parts Em 𝒟 hIn hω hm c hc
  obtain ⟨C₄, hC₄, hsyn⟩ := syn_tot Em 𝒟 hIn hω hm (c / 2) (half_pos hc) N k h
  set D₀ := Real.sqrt (2 * P.n₀.factorial) with hD₀
  have hD0 : 0 ≤ D₀ := Real.sqrt_nonneg _
  set I₁ := ∫ a, ‖h a‖ with hI₁
  have hI₁0 : 0 ≤ I₁ := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (((hid.and (ana_st Em 𝒟 hIn hω hm c hc)).and ((ev_negl (c / 2) (half_pos hc) N).and ev_margin)).and (hsyn.and (eventually_ge_atTop (max L₁ L₂))))
  refine ⟨(P.n₀ + 1) * (2 * (C₁ * D₀) + C₄ * D₀) + I₁ * C₃, L₀, fun L hL 𝒯 I 𝒩 e D q v hfit h𝒩 hD hv => ?_⟩
  obtain ⟨⟨⟨hid, hana⟩, ⟨hL1, hneg⟩, -, -, hs0, hs16, hs3⟩, hsyn, hLm⟩ := hL₀ L hL
  have hLp : 0 ≤ L := by linarith
  have hb := (hfr L ((le_max_right _ _).trans hLm)).2 𝒯 I 𝒩 hfit h𝒩
  have hv' := state_cells Em hLp hv
  have hq := state_nonneg Em hv
  have hLN : 0 ≤ L ^ (-(N : ℝ)) := by positivity
  have hD' : ∀ u w, D u w = totI T h (e w) (u w) := hD
  have hDn : ∀ u, ‖D u‖ ≤ I₁ * ‖u‖ := fun u => by
    refine fam_norm_le (by positivity) fun s => ?_
    refine (Finset.sum_le_sum fun w _ => (pow_le_pow_left₀ (norm_nonneg _) (by rw [hD']; exact totI_norm T h (e w) (u w)) 2 : ‖D u w‖ ^ 2 ≤ (I₁ * ‖u w‖) ^ 2)).trans ?_
    simp only [mul_pow]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (fam_sum_sq_le u s) (sq_nonneg _)
  -- the symbol
  let f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ := fun w n o l => Gf h (e w ∘ o) l
  have ef : (Sym.diag fun w _ o l => ∫ a : Fin k → Vec3, h a * Complex.exp (Complex.I * ((∑ i, ((totals o l i).1 * (a (e w i)).2.2 - (totals o l i).2.1 0 * (a (e w i)).1 - (totals o l i).2.1 1 * (a (e w i)).2.1) : ℝ) : ℂ))) = Sym.diag f :=
    congrArg Sym.diag (funext fun w => funext fun n => funext fun o => funext fun l => Gf_totals h (e w) o l)
  rw [ef]
  have hS : IsSym P K₁ L 1 (Sym.diag f) := hK₁ L hL1 I (fun w n o => e w ∘ o) (fun w n π o l => Gf_perm h (e w ∘ o) π l) fun w n n' π o l l' _ hl => Gf_merge h (e w ∘ o) π hl
  let a : ∀ n : Fin (P.n₀ + 1), Pl T (NIx 𝒯 𝒩 n) n := fun n => anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v
  let m : ∀ n : Fin (P.n₀ + 1), NIx 𝒯 𝒩 n → Fin n → Fin k := fun n x => e x.1 ∘ x.2.fac
  have hB : ∀ n : Fin (P.n₀ + 1), IsBlk P K₂ L 1 (fun x : NIx 𝒯 𝒩 n => nbase x) (fun x : NIx 𝒯 𝒩 n => nbase x) (dg fun x => tot 𝒟 h (m n x)) := fun n => (hK₂ n (Nat.lt_succ_iff.1 n.2) L hL1 (NIx 𝒯 𝒩 n) fun x => nbase x).2 (m n)
  choose x hx using fun n : Fin (P.n₀ + 1) => exists_totP h (m n) (a n)
  have hst : ∀ n : Fin (P.n₀ + 1), IsState Em (c / 2) L (26 / 25 * P.Y) (D₀ * q) (I := Idx.pts (NIx 𝒯 𝒩 n) n) (fun x => pReg x.2 (L ^ (1 / 3 : ℝ) / 8 - 3 * stp L) Set.univ) (a n) := fun n =>
    hana 𝒯 I 𝒩 hb n (Nat.lt_succ_iff.1 n.2) (L ^ (1 / 3 : ℝ) / 8) q v hfit h𝒩 (by linarith) hv'
  have hstep : ∀ n : Fin (P.n₀ + 1), ‖synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (full 𝒩 n (blkD T (fun x : NIx 𝒯 𝒩 n => nbase x) L (dg fun x => tot 𝒟 h (m n x)) (a n) - x n)) -
      (D (synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (full 𝒩 n (a n))) - synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (full 𝒩 n (x n)))‖ ≤ (2 * (C₁ * D₀) + C₄ * D₀) * q * L ^ (-(N : ℝ)) := fun n => by
    have hn := Nat.lt_succ_iff.1 n.2
    have h3 : IsState Em (c / 2) L (26 / 25 * P.Y) (D₀ * q) (I := Idx.pts (NIx 𝒯 𝒩 n) n) (ptReg (fun x : NIx 𝒯 𝒩 n => nbase x) (𝒟.ε₁ * L)) (a n) := state_mono Em (hst n) hLp le_rfl le_rfl le_rfl fun x => reg_pt₁ 𝒟 (by linarith) hfit x
    have h5 := h₁ L ((le_max_left _ _).trans hLm) (NIx 𝒯 𝒩 n) n (fun x => nbase x) (m n) (D₀ * q) (a n) (x n) hn h3 (hx n)
    have h6 := hsyn 𝒯 I 𝒩 hb n hn _ (26 / 25 * P.Y) (D₀ * q) (fun w i => e w i) D (a n) (x n) hD' hfit h𝒩 (by rw [hs16]; linarith) (by linarith) (hst n) (hx n)
    calc _ ≤ 2 * (C₁ * (D₀ * q) * L ^ (-(N : ℝ))) + C₄ * (D₀ * q) * L ^ (-(N : ℝ)) :=
          (norm_sub_le _ _).trans (add_le_add ((synP_norm Em 𝒟 hm hb _ _).trans (mul_le_mul sqrt_two_le ((full_norm 𝒩 n _).trans h5) (norm_nonneg _) (by norm_num))) h6)
      _ = _ := by ring
  have e1 : opCut Em 𝒟 𝒯 L 𝒩 𝒩 (Sym.diag f) v - D v = ∑ n : Fin (P.n₀ + 1), (synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (full 𝒩 n (blkD T (fun x : NIx 𝒯 𝒩 n => nbase x) L (dg fun x => tot 𝒟 h (m n x)) (a n) - x n)) -
      (D (synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (full 𝒩 n (a n))) - synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (full 𝒩 n (x n)))) + D (sumP Em 𝒟 hm hb v - v) := by
    rw [opCut_parts Em 𝒟 hm hb hb hL1 hS v, map_sub D]
    unfold sumP
    rw [map_sum D, ← add_sub_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have h2 : blkP 𝒟 L 𝒩 𝒩 (Sym.diag f) n (a n) = full 𝒩 n (blkD T (fun x : NIx 𝒯 𝒩 n => nbase x) L (dg fun x => tot 𝒟 h (m n x)) (a n)) :=
      blkP_diag 𝒟 (T := T) (𝒩 := 𝒩) (n := (n : ℕ)) (f := f) (fun w o l l' h1 h2 => Gf_congr h (e w ∘ o) h1 h2) hL1 hS (hB n) (a n)
    change synP Em 𝒟 hm hb _ (blkP 𝒟 L 𝒩 𝒩 (Sym.diag f) n (a n)) = _
    rw [h2, map_sub, map_sub]; abel
  rw [e1]
  have h6 : sml (c / 2) L ≤ L ^ (-(N : ℝ)) := le_trans (le_mul_of_one_le_left (sml_pos _ _).le (Real.one_le_rpow hL1 (by norm_num))) hneg
  calc _ ≤ (P.n₀ + 1) * ((2 * (C₁ * D₀) + C₄ * D₀) * q * L ^ (-(N : ℝ))) + I₁ * (C₃ * q * L ^ (-(N : ℝ))) :=
        (norm_add_le _ _).trans (add_le_add (sum_parts_le P.n₀ _ hstep) ((hDn _).trans (mul_le_mul_of_nonneg_left ((hid 𝒯 I 𝒩 hb q v hfit h𝒩 hv').trans (mul_le_mul_of_nonneg_left h6 (by positivity))) hI₁0)))
    _ = _ := by ring

end

end StepsOne
end IsingCompleteness
