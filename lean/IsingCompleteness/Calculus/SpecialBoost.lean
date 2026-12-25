-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostComm
public import IsingCompleteness.Calculus.SpecialBoostCut
public import IsingCompleteness.Calculus.SpecialBoostFine
public import IsingCompleteness.Calculus.SpecialBoostSub
public import IsingCompleteness.Calculus.AssemblyFields

/-!
# Commutators of the operators of the calculus with small boosts
-/

@[expose] public section

namespace IsingCompleteness.Bst
open Steps StepsComp
open scoped BigOperators InnerProductSpace SchwartzMap Topology
open MeasureTheory Filter

section aux
variable {P : CalcParam}

theorem isSym_mono {K K' : ℕ → ℝ} {L A : ℝ} {I J : Idx} {Ψ : Sym I J} (h : IsSym P K L A Ψ) (hK : ∀ N, K N ≤ K' N) : IsSym P K' L A Ψ where
  scale_pos := h.scale_pos
  amp := h.amp
  perm := h.perm
  smooth := h.smooth
  row N w n o l hl s := (h.row N w n o l hl s).trans (by
    have := h.amp
    have := Real.rpow_nonneg h.scale_pos.le (P.δ * N)
    gcongr
    exact hK N)
  col N z n t l hl s := (h.col N z n t l hl s).trans (by
    have := h.amp
    have := Real.rpow_nonneg h.scale_pos.le (P.δ * N)
    gcongr
    exact hK N)
  merge := h.merge
  occupied := h.occupied
  sep := h.sep

theorem flat_mono {K K' : ℕ → ℝ} {L A : ℝ} {I J : Idx} {Ψ : Sym I J} (hA : 0 ≤ A) (h : Flat P K L A Ψ) (hK : ∀ N, K N ≤ K' N) : Flat P K' L A Ψ :=
  ⟨fun N w n o l hl s => (h.1 N w n o l hl s).trans (mul_le_mul_of_nonneg_right (hK N) hA),
   fun N z n t l hl s => (h.2 N z n t l hl s).trans (mul_le_mul_of_nonneg_right (hK N) hA)⟩

/-- The ball of radius `L^{1 + 2 δ}` about the origin in every component and factor. -/
def ballReg (P : CalcParam) (L : ℝ) (I : Idx) : Reg I := fun _ => {x | dist x.2 0 ≤ L ^ (1 + 2 * P.δ)}

theorem nbhd_ball_sub {I : Idx} {B : Reg I} {r R : ℝ} (h : ∀ w, B w ⊆ {x | dist x.2 0 ≤ R}) (w : I.W) :
    Reg.nbhd r B w ⊆ {x | dist x.2 0 ≤ r + R} := by
  rintro x ⟨y, hy, hxy⟩
  exact (dist_triangle x.2 y 0).trans (add_le_add hxy (h w hy))

theorem cellReg_sub_ball {L r : ℝ} (hr : 0 ≤ r) {k : ℕ} {I : Idx}
    (hball : ∀ w, ∀ p ∈ fN P L k I w, (fG P L k).D p.2 ⊆ {x | dist x 0 ≤ L ^ (1 + 2 * P.δ)}) (w : I.W) :
    cellReg (fG P L k) (fN P L k I) r w ⊆ ballReg P L I w := by
  rintro x ⟨c, hc, hx⟩
  exact hball w (x.1, c) hc (hx x.2 (by rw [dist_self]; exact hr))

theorem pow_three_two {L : ℝ} (hL : 1 ≤ L) : L ^ (1 / 50 : ℝ) * L ^ (-3 : ℝ) ≤ L ^ (-2 : ℝ) := by
  have hL0 : 0 < L := by linarith
  rw [← Real.rpow_add hL0]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

theorem pow_two_inv {L : ℝ} (hL : 1 ≤ L) : L ^ (-2 : ℝ) ≤ L⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

theorem pow_two_32 {L : ℝ} (hL : 1 ≤ L) : L ^ (-2 : ℝ) ≤ L ^ (-(3 / 2) : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

theorem pow_inv_three_two {L : ℝ} (hL : 1 ≤ L) : L⁻¹ * L ^ (-3 : ℝ) ≤ L ^ (-2 : ℝ) := by
  have hL0 : 0 < L := by linarith
  rw [← Real.rpow_neg_one, ← Real.rpow_add hL0]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

/-- Numeric bounds at large scales for the regions and energies. -/
theorem ev_grid (P : CalcParam) (𝒟 : OpData P) : ∀ᶠ L : ℝ in atTop,
    1 ≤ L ∧ 1000 ≤ Real.log L ∧ L ^ (-(1 / 2) : ℝ) ≤ 1 / 1000 ∧
    2 * L ^ (1 + P.δ) + 2 * (𝒟.reach * L) + L ^ (1 / 4 : ℝ) ≤ L ^ (1 + 2 * P.δ) / 4 ∧
    L ^ (1 + 2 * P.δ) + 4 * L ^ (1 / 4 : ℝ) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) ∧
    8 * L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 3 : ℝ) := by
  have hδ : 0 < P.δ := P.δ_pos
  have hhalf : Tendsto (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) atTop (nhds 0) := tendsto_rpow_neg_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1000,
    hhalf.eventually_le_const (show (0 : ℝ) < 1 / 1000 by norm_num),
    rpow_small 2 (ε := 1 / 12) (r := 1 + P.δ) (s := 1 + 2 * P.δ) (by norm_num) (by linarith),
    rpow_small (2 * 𝒟.reach) (ε := 1 / 12) (r := 1) (s := 1 + 2 * P.δ) (by norm_num) (by linarith),
    rpow_small 1 (ε := 1 / 12) (r := 1 / 4) (s := 1 + 2 * P.δ) (by norm_num) (by linarith),
    log_small (1 + 2 * P.δ) (ε := 1) (s := 1 / 100) one_pos (by norm_num),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).eventually_ge_atTop (Real.log 5),
    rpow_small 8 (ε := 1) (r := 1 / 4) (s := 1 / 3) one_pos (by norm_num)] with L hL1 hlog hneg a1 a2 a3 a4 a5 a6
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_one] at a2
  rw [one_mul] at a3 a4 a6
  have h4p : L ^ (1 / 4 : ℝ) ≤ L ^ (1 + 2 * P.δ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  refine ⟨hL1, hlog, hneg, by linarith, ?_, a6⟩
  calc L ^ (1 + 2 * P.δ) + 4 * L ^ (1 / 4 : ℝ) ≤ 5 * L ^ (1 + 2 * P.δ) := by linarith
    _ = Real.exp (Real.log 5 + (1 + 2 * P.δ) * Real.log L) := by
        rw [Real.rpow_def_of_pos hL0, Real.exp_add, Real.exp_log (by norm_num), mul_comm (Real.log L)]
    _ ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) := Real.exp_le_exp.2 (by linarith)

end aux

section grid
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

set_option maxHeartbeats 1600000 in
/-- **Commutator on one fine-grid cutting**: both on any state on the fine cells and on the image of `1 - ξ`. -/
theorem cut_comm_fine (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) :
    ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ (K' : ℕ → ℝ), (∀ N, 1 ≤ K' N) → ∀ c > 0,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) (I : Idx) (Ψ : Sym I I) (q Y τ : ℝ) (j : Fin 2) (u : T.Fam I),
        IsSym P K' L 1 Ψ → Flat P K' L 1 Ψ → (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ K' 0 * L) →
        |τ| ≤ 1 → Y ≤ 401 / 400 * P.Y → IsState Em c L Y q (cellReg (fG P L k) (fN P L k I) (L ^ (1 / 3 : ℝ) / 6)) u →
          ‖opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) Ψ (T.boostStep I j L τ u) -
              T.boostStep I j L τ (opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) Ψ u)‖ ≤ C * (L⁻¹ * q + q * L ^ (-2 : ℝ)) ∧
          ∀ (ξ : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ),
            IsSym P K' L 1 (Sym.diag fun w n o l => 1 - ξ w n o l) → Flat P K' L 1 (Sym.diag fun w n o l => 1 - ξ w n o l) →
            (∀ w z n o t l, Room P.m P.Y (1 / 6) l → (∀ᶠ l' in nhds l, Ψ w z n o t l' = Ψ w z n o t l) ∨ ∀ᶠ l' in nhds l, ξ w n o l' = 1) →
              ‖opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) Ψ
                  (T.boostStep I j L τ (opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) (Sym.diag fun w n o l => 1 - ξ w n o l) u)) -
                T.boostStep I j L τ (opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) Ψ
                  (opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) (Sym.diag fun w n o l => 1 - ξ w n o l) u))‖ ≤ C * (q * L ^ (-2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hone_all⟩ := opCut_one Em hIn hω hm
  refine ⟨C₁, hC₁, fun 𝒟 h𝒟 K' hK'1 c hc => ?_⟩
  obtain ⟨c₁, hc₁, himg⟩ := nr_img Em 𝒟 hIn hω hm K' c hc
  obtain ⟨C_im, hC_im, himg⟩ := himg 3
  obtain ⟨c₂, hc₂, hV⟩ := nr_V Em 𝒟 hIn hω hm c₁ hc₁
  have hc₃ : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  obtain ⟨Cc, hCc, hcomm⟩ := comm_n Em 𝒟 hIn hω hm K' (min c₁ c₂) hc₃ 2
  obtain ⟨C_cut, hC_cut, hcore⟩ := cut_core Em 𝒟 hIn hω hm K' c hc 2
  obtain ⟨L_fr, _, hfr⟩ := Steps.exists_frame_one Em hIn hω P.n₀ 𝒟.ε₁
  obtain ⟨⟨C_one, L_one, hone⟩, -⟩ := hone_all 𝒟 h𝒟 c hc 3
  obtain ⟨C_ap, L_ap, hap⟩ := opCut_apply Em 𝒟 hIn hω hm K'
  set C_tot : ℝ := C_cut * (Cc * (3 * C_im) + 1) + 2 * |C_ap| * |C_one| with hC_tot
  refine ⟨C_tot, by positivity, ?_⟩
  filter_upwards [ev_en P, fine_at P 𝒟.ε₁_pos, himg, hV, hcomm, hcore, eventually_ge_atTop L_fr, eventually_ge_atTop L_one, eventually_ge_atTop L_ap, Asm.self_exp]
    with L hen hfa himg hV hcomm hcore hLfr hLone hLap hself
  obtain ⟨hL1, _, _, _, hY2, hmar, hs0, hstp⟩ := hen
  intro k I Ψ q Y τ j u hΨ hf hnear hτ hY hu
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := (norm_nonneg _).trans hu.norm
  have hY0 : 0 < P.Y := Steps.Y_pos P
  set 𝒯 := fG P L k
  set 𝒩 := fN P L k I
  have hfit_cel : 𝒯.Fits (cel L) (L ^ (1 / 3 : ℝ)) := hfa.fits k
  have hfit : 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) := Spc.Fits_mono hfit_cel hfa.cut le_rfl
  have h𝒩 : Short L 𝒩 := hfa.short k I
  have hcell : ∀ z, ∀ p ∈ 𝒩 z, 𝒯.D p.2 ⊆ {x | dist x 0 ≤ L ^ (1 + 2 * P.δ)} := hfa.ball k I
  have hb : FrameB Em P.n₀ 𝒩 := (hfr L hLfr).2 𝒯 I 𝒩 hfit h𝒩
  have ha : ‖Spc.bpar j τ‖ ≤ 1 := Spc.bpar_norm j hτ
  have hpow3 : L ^ (-((3 : ℕ) : ℝ)) = L ^ (-3 : ℝ) := by norm_num
  have hpow2 : L ^ (-((2 : ℕ) : ℝ)) = L ^ (-2 : ℝ) := by norm_num
  have hp32 := pow_three_two hL1
  -- tool to run `nr_img` + `nr_V` + `comm_n` for any `Θ`
  have run_Θ : ∀ (Θ : Sym I I), IsSym P K' L 1 Θ →
      let w : Prt T P 𝒩 := bl 𝒟 L Θ fun n => Steps.anaP Em 𝒟 hm hb (fin_le n) u
      ∀ n : Fin (P.n₀ + 1),
        ‖Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (VL T (NIx 𝒯 𝒩 (n : ℕ)) n L (Spc.bpar j τ) (w n)) -
            VL T (NIx 𝒯 𝒩 (n : ℕ)) n L (Spc.bpar j τ) (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (w n))‖ ≤
          Cc * (L⁻¹ * (C_im * q) + 2 * C_im * (q * L ^ (-2 : ℝ))) ∧
        ∀ (ξ : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ),
          Θ = Sym.diag (fun w n o l => 1 - ξ w n o l) →
          IsSym P K' L 1 (Sym.diag fun w n o l => 1 - ξ w n o l) → Flat P K' L 1 (Sym.diag fun w n o l => 1 - ξ w n o l) →
          (∀ w z n o t l, Room P.m P.Y (1 / 6) l → (∀ᶠ l' in nhds l, Ψ w z n o t l' = Ψ w z n o t l) ∨ ∀ᶠ l' in nhds l, ξ w n o l' = 1) →
            ‖Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (VL T (NIx 𝒯 𝒩 (n : ℕ)) n L (Spc.bpar j τ) (w n)) -
                VL T (NIx 𝒯 𝒩 (n : ℕ)) n L (Spc.bpar j τ) (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (w n))‖ ≤
              Cc * (2 * C_im * (q * L ^ (-2 : ℝ))) := by
    intro Θ hΘ w n
    obtain ⟨_, hvs, y, hw⟩ := himg 𝒯 I 𝒩 hb Θ q Y u hfit h𝒩 hY hΘ hu
    have hr2 : 0 ≤ L ^ (1 / 3 : ℝ) / 6 - 7 * stp L := by linarith
    have hr3 : 0 ≤ L ^ (1 / 3 : ℝ) / 6 - 7 * stp L - L ^ (1 / 4 : ℝ) := by linarith
    have hr1 : 0 ≤ L ^ (1 / 3 : ℝ) / 6 - 3 * stp L := by linarith
    have hmw := hV 𝒯 I 𝒩 (L ^ (1 / 3 : ℝ) / 6 - 7 * stp L) (C_im * q) (C_im * q * L ^ (-((3 : ℕ) : ℝ))) (201 / 200 * P.Y) τ j w y hcell hr2 hτ le_rfl hw
    have hy_st : IsState Em (min c₁ c₂) L (21 / 20 * P.Y) (C_im * q) (I := Idx.pts (NIx 𝒯 𝒩 (n : ℕ)) n) (ptReg (fun x => nbase x) (cel L)) (y n) :=
      Spc.isState_mono Em (hw.st n) (min_le_left _ _) hL0.le (by linarith) le_rfl fun x z hz => hfit_cel.small (x.2.1 z.1).2 (pReg_sub x.2 hr2 Set.univ hz)
    have hVy_st : IsState Em (min c₁ c₂) L (21 / 20 * P.Y) (C_im * q) (I := Idx.pts (NIx 𝒯 𝒩 (n : ℕ)) n) (ptReg (fun x => nbase x) (cel L)) (VL T (NIx 𝒯 𝒩 (n : ℕ)) n L (Spc.bpar j τ) (y n)) :=
      Spc.isState_mono Em (hmw.st n) (min_le_right _ _) hL0.le (hY2.trans (by linarith)) le_rfl fun x z hz => hfit_cel.small (x.2.1 z.1).2 (pReg_sub x.2 hr3 Set.univ hz)
    have hv_st : IsState Em (min c₁ c₂) L (21 / 20 * P.Y) (C_im * q) (I := Idx.pts (NIx 𝒯 𝒩 (n : ℕ)) n) (ptReg (fun x => nbase x) (cel L)) (Steps.anaP Em 𝒟 hm hb (fin_le n) u) :=
      Spc.isState_mono Em (hvs n) (min_le_left _ _) hL0.le (by linarith) le_rfl fun x z hz => hfit_cel.small (x.2.1 z.1).2 (pReg_sub x.2 hr1 Set.univ hz)
    have hc_both := hcomm 𝒯 I 𝒩 Ψ (C_im * q) (C_im * q * L ^ (-((3 : ℕ) : ℝ))) (Spc.bpar j τ) n (w n) (y n) (fin_le n) hΨ hf hnear ha hy_st hVy_st (hw.near n)
    have hδ_le : L ^ (1 / 50 : ℝ) * (C_im * q * L ^ (-((3 : ℕ) : ℝ))) + C_im * q * L ^ (-((2 : ℕ) : ℝ)) ≤ 2 * C_im * (q * L ^ (-2 : ℝ)) := by
      rw [hpow3, hpow2]
      calc L ^ (1 / 50 : ℝ) * (C_im * q * L ^ (-3 : ℝ)) + C_im * q * L ^ (-2 : ℝ)
          = C_im * q * (L ^ (1 / 50 : ℝ) * L ^ (-3 : ℝ)) + C_im * q * L ^ (-2 : ℝ) := by ring
        _ ≤ C_im * q * L ^ (-2 : ℝ) + C_im * q * L ^ (-2 : ℝ) := add_le_add (mul_le_mul_of_nonneg_left hp32 (by positivity)) le_rfl
        _ = _ := by ring
    refine ⟨hc_both.1.trans (mul_le_mul_of_nonneg_left (by linarith) hCc), fun ξ hΘeq hξ hfξ hdis => ?_⟩
    have hc2 := hc_both.2 ξ hξ hfξ hdis (Steps.anaP Em 𝒟 hm hb (fin_le n) u) hv_st (by rw [← hΘeq]; rfl)
    exact hc2.trans (mul_le_mul_of_nonneg_left hδ_le hCc)
  constructor
  · -- Part 1: `Θ = Spc.oneSym I`
    have h30 : 0 ≤ L ^ (1 / 3 : ℝ) := by positivity
    have hone_sym : IsSym P K' L 1 (Spc.oneSym I) := isSym_mono (Spc.oneSym_isSym P hL1) hK'1
    set β₁ : ℝ := Cc * (L⁻¹ * (C_im * q) + 2 * C_im * (q * L ^ (-2 : ℝ)))
    have hβ₁0 : 0 ≤ β₁ := by positivity
    have h1 := hcore 𝒯 I 𝒩 hb (Spc.oneSym I) Ψ q Y τ β₁ j u hfit h𝒩 hcell hone_sym hΨ hτ hY hu hβ₁0 fun n => (run_Θ (Spc.oneSym I) hone_sym n).1
    rw [hpow2] at h1
    set u₁ := opCut Em 𝒟 𝒯 L 𝒩 𝒩 (Spc.oneSym I) u
    have hu_st8 : IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) u :=
      Spc.isState_mono Em hu le_rfl hL0.le (le_trans hY (by linarith)) le_rfl fun w x hx => by
        obtain ⟨c0, hc1, hc2⟩ := hx
        exact ⟨c0, hc1, fun y hy => hc2 y (le_trans hy (by linarith))⟩
    have hu₁ : ‖u₁ - u‖ ≤ |C_one| * q * L ^ (-3 : ℝ) := by
      have h2 := hone L hLone 𝒯 I 𝒩 q u hfit h𝒩 hu_st8
      rw [hpow3] at h2
      refine h2.trans ?_
      have : 0 ≤ q * L ^ (-3 : ℝ) := by positivity
      calc C_one * q * L ^ (-3 : ℝ) = C_one * (q * L ^ (-3 : ℝ)) := by ring
        _ ≤ |C_one| * (q * L ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self _) this
        _ = _ := by ring
    set O := opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ
    set V := T.boostStep I j L τ
    have hOn : ∀ x, ‖O x‖ ≤ |C_ap| * L ^ (1 / 50 : ℝ) * ‖x‖ := fun x => by
      have hop : ‖O‖ ≤ |C_ap| * L ^ (1 / 50 : ℝ) := (hap L hLap L 𝒯 I I 𝒩 𝒩 Ψ 1 le_rfl hself hfit h𝒩 h𝒩 hΨ).1.trans (by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      exact O.le_of_opNorm_le hop x
    have herr : ‖(O (V u) - V (O u)) - (O (V u₁) - V (O u₁))‖ ≤ 2 * |C_ap| * |C_one| * (q * L ^ (-2 : ℝ)) := by
      have e : (O (V u) - V (O u)) - (O (V u₁) - V (O u₁)) = V (O (u₁ - u)) - O (V (u₁ - u)) := by
        simp only [map_sub]; abel
      rw [e]
      have b1 : ‖V (O (u₁ - u))‖ ≤ |C_ap| * L ^ (1 / 50 : ℝ) * (|C_one| * q * L ^ (-3 : ℝ)) := by
        rw [Spc.boostStep_norm I j hL0]
        exact (hOn _).trans (mul_le_mul_of_nonneg_left hu₁ (by positivity))
      have b2 : ‖O (V (u₁ - u))‖ ≤ |C_ap| * L ^ (1 / 50 : ℝ) * (|C_one| * q * L ^ (-3 : ℝ)) := by
        refine (hOn _).trans ?_
        rw [Spc.boostStep_norm I j hL0]
        exact mul_le_mul_of_nonneg_left hu₁ (by positivity)
      refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans ?_)
      calc |C_ap| * L ^ (1 / 50 : ℝ) * (|C_one| * q * L ^ (-3 : ℝ)) + |C_ap| * L ^ (1 / 50 : ℝ) * (|C_one| * q * L ^ (-3 : ℝ))
          = 2 * |C_ap| * |C_one| * q * (L ^ (1 / 50 : ℝ) * L ^ (-3 : ℝ)) := by ring
        _ ≤ 2 * |C_ap| * |C_one| * q * L ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hp32 (by positivity)
        _ = _ := by ring
    have e_tot : O (V u) - V (O u) = ((O (V u) - V (O u)) - (O (V u₁) - V (O u₁))) + (O (V u₁) - V (O u₁)) := by abel
    rw [e_tot]
    set S := L⁻¹ * q + q * L ^ (-2 : ℝ)
    have hLq : L⁻¹ * q ≤ S := le_add_of_nonneg_right (by positivity)
    have hq2 : q * L ^ (-2 : ℝ) ≤ S := le_add_of_nonneg_left (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add herr h1).trans ?_)
    have k1 : β₁ + q * L ^ (-2 : ℝ) ≤ (Cc * (3 * C_im) + 1) * S := by
      have m1 : Cc * C_im * (L⁻¹ * q) ≤ Cc * C_im * S := mul_le_mul_of_nonneg_left hLq (by positivity)
      have m2 : Cc * (2 * C_im) * (q * L ^ (-2 : ℝ)) ≤ Cc * (2 * C_im) * S := mul_le_mul_of_nonneg_left hq2 (by positivity)
      calc β₁ + q * L ^ (-2 : ℝ) = Cc * C_im * (L⁻¹ * q) + Cc * (2 * C_im) * (q * L ^ (-2 : ℝ)) + q * L ^ (-2 : ℝ) := by ring
        _ ≤ Cc * C_im * S + Cc * (2 * C_im) * S + S := by linarith
        _ = (Cc * (3 * C_im) + 1) * S := by ring
    have k2 : 2 * |C_ap| * |C_one| * (q * L ^ (-2 : ℝ)) ≤ 2 * |C_ap| * |C_one| * S :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    calc 2 * |C_ap| * |C_one| * (q * L ^ (-2 : ℝ)) + C_cut * (β₁ + q * L ^ (-2 : ℝ))
        ≤ 2 * |C_ap| * |C_one| * S + C_cut * ((Cc * (3 * C_im) + 1) * S) := add_le_add k2 (mul_le_mul_of_nonneg_left k1 hC_cut)
      _ = C_tot * S := by rw [hC_tot]; ring
  · -- Part 2: `Θ = Sym.diag fun w n o l => 1 - ξ w n o l`
    intro ξ hξ hfξ hdis
    set Θ := Sym.diag fun w n o l => 1 - ξ w n o l
    set β₂ : ℝ := Cc * (2 * C_im * (q * L ^ (-2 : ℝ)))
    have hβ₂0 : 0 ≤ β₂ := by positivity
    have h2 := hcore 𝒯 I 𝒩 hb Θ Ψ q Y τ β₂ j u hfit h𝒩 hcell hξ hΨ hτ hY hu hβ₂0 fun n => (run_Θ Θ hξ n).2 ξ rfl hξ hfξ hdis
    rw [hpow2] at h2
    have hq20 : 0 ≤ q * L ^ (-2 : ℝ) := by positivity
    refine h2.trans ?_
    have k1 : C_cut * (Cc * (2 * C_im) + 1) ≤ C_tot := by
      rw [hC_tot]
      have : 0 ≤ C_cut * (Cc * C_im) := by positivity
      have : 0 ≤ 2 * |C_ap| * |C_one| := by positivity
      linarith
    calc C_cut * (β₂ + q * L ^ (-2 : ℝ)) = C_cut * (Cc * (2 * C_im) + 1) * (q * L ^ (-2 : ℝ)) := by ring
      _ ≤ C_tot * (q * L ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_right k1 hq20

/-- **Changing the region to a larger ball** for states with energies up to `1003 / 1000 Y`. -/
theorem grid_eq_ball (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (𝒟 : OpData P) (hEq : Asm.CutEq Em 𝒟 𝒟) (K' : ℕ → ℝ) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (I : Idx) (R₁ R₂ : Reg I) (Ψ : Sym I I) (q E : ℝ) (x : T.Fam I),
      IsSym P K' L 1 Ψ → (∀ w, R₁ w ⊆ {z | dist z.2 0 ≤ L ^ (1 + 2 * P.δ) / 4}) → (∀ w, R₁ w ⊆ R₂ w) →
      (∀ w, R₂ w ⊆ {z | dist z.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))}) → E ≤ 1003 / 1000 * P.Y →
      IsState Em c L E q R₁ x →
        ‖opGrid Em 𝒟 L R₁ Ψ x - opGrid Em 𝒟 L R₂ Ψ x‖ ≤ C * (q * L ^ (-2 : ℝ)) := by
  obtain ⟨c_f, hc_f, L_f, hfsp⟩ := fine_split Em hIn hω hm 𝒟 c hc
  obtain ⟨C_gs, hC_gs, hgs⟩ := Asm.grid_sum Em 𝒟 hIn hω hm K' hc 2
  obtain ⟨C_sn, hC_sn, hsn⟩ := Asm.opSum_norm₀ Em 𝒟 hIn hω hm K'
  obtain ⟨C_se, hC_se, hse⟩ := Asm.sum_eq Em 𝒟 hIn hω hm hEq K' hc_f 2
  obtain ⟨L_tb, htb⟩ := Tame.of_ball P 𝒟.reach (Asm.reach_pos 𝒟).le
  refine ⟨2 * C_gs + 2 * C_sn + P.grids * (2 * C_se), by positivity, ?_⟩
  filter_upwards [ev_grid P 𝒟, fine_at P 𝒟.ε₁_pos, eventually_ge_atTop L_f, hgs, hsn, hse, eventually_ge_atTop L_tb, Asm.tgt_ok 𝒟, Asm.self_exp, Asm.exp_neg_pow 2 hc_f (1 / 50)]
    with L hev hfa hLf hgs hsn hse hLtb htgt hself hexp
  obtain ⟨hL1, hlog, _, _, _, _⟩ := hev
  intro I R₁ R₂ Ψ q E x hΨ hR₁ hR₁₂ hR₂ hE hx
  have hL0 : 0 < L := by linarith
  have hY0 : 0 < P.Y := Steps.Y_pos P
  have hq : 0 ≤ q := (norm_nonneg _).trans hx.norm
  have hpow2 : L ^ (-((2 : ℕ) : ℝ)) = L ^ (-2 : ℝ) := by norm_num
  have hR₁_exp : ∀ w, R₁ w ⊆ {z | dist z.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := fun w => (hR₁₂ w).trans (hR₂ w)
  have hC₁ : IsCell L R₁ := fun w => ⟨fun _ => 0, hR₁_exp w⟩
  have hC₂ : IsCell L R₂ := fun w => ⟨fun _ => 0, hR₂ w⟩
  have hB₁ : ∀ w, Asm.InBalls (Asm.Rb L) (R₁ w) := hC₁.balls hL0.le
  have hB₂ : ∀ w, Asm.InBalls (Asm.Rb L) (R₂ w) := hC₂.balls hL0.le
  have hT₁ : Asm.TgtOK 𝒟 L L R₁ Ψ := htgt L le_rfl I I R₁ Ψ hΨ.occupied ((htb L hLtb I I R₁ Ψ hR₁_exp).two le_rfl hL1)
  have hT₂ : Asm.TgtOK 𝒟 L L R₂ Ψ := htgt L le_rfl I I R₂ Ψ hΨ.occupied ((htb L hLtb I I R₂ Ψ hR₂).two le_rfl hL1)
  have hx₂ : IsState Em c L E q R₂ x := Spc.isState_mono Em hx le_rfl hL0.le le_rfl le_rfl hR₁₂
  have g1 := hgs I I R₁ Ψ 1 q E x hΨ hB₁ hT₁ (by linarith) hx
  have g2 := hgs I I R₂ Ψ 1 q E x hΨ hB₂ hT₂ (by linarith) hx₂
  rw [hpow2, mul_one] at g1 g2
  obtain ⟨u, hu, hu'⟩ := hfsp L hLf I R₁ x E q hR₁ (by linarith) hx
  have hd : 1 / (8 * Real.log L) ≤ 1 / 8000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd0 : 0 < 1 + 1 / (8 * Real.log L) := by positivity
  have h30 : 0 ≤ L ^ (1 / 3 : ℝ) := by positivity
  have h40 : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
  have hE' : (1 + 1 / (8 * Real.log L)) * E ≤ 41 / 40 * P.Y :=
    le_trans (mul_le_mul_of_nonneg_left hE hd0.le)
      (le_trans (mul_le_mul_of_nonneg_right (by linarith : 1 + 1 / (8 * Real.log L) ≤ 8001 / 8000) (by positivity)) (by linarith))
  have hterm : ∀ k ∈ Finset.range P.grids, ‖opSum Em 𝒟 L R₁ Ψ (u k) - opSum Em 𝒟 L R₂ Ψ (u k)‖ ≤ 2 * C_se * (q * L ^ (-2 : ℝ)) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    obtain ⟨u_cel, u_nb⟩ := hu' k hk'
    have hfit : CutFine (fG P L k) 𝒟.ε₁ L L := Spc.Fits_mono (hfa.fits k) hfa.cut le_rfl
    have h𝒩 : Short L (fN P L k I) := hfa.short k I
    have hRch : Reach 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) Ψ := fine_reach 𝒟 hΨ k
    have u_cel7 : IsState Em c_f L ((1 + 1 / (8 * Real.log L)) * E) q (cellReg (fG P L k) (fN P L k I) (L ^ (1 / 3 : ℝ) / 7)) (u k) :=
      Spc.isState_mono Em u_cel le_rfl hL0.le le_rfl le_rfl fun w z ⟨c0, hc1, hc2⟩ =>
        ⟨c0, hc1, fun y hy => hc2 y (le_trans hy (by linarith))⟩
    have u_nb1 : IsState Em c_f L ((1 + 1 / (8 * Real.log L)) * E) q (R₁.nbhd (3 * L ^ (1 / 4 : ℝ))) (u k) :=
      Spc.isState_mono Em u_nb le_rfl hL0.le le_rfl le_rfl fun w z ⟨y, hy, hzy⟩ =>
        ⟨y, hy, le_trans hzy (by linarith)⟩
    have u_nb2 : IsState Em c_f L ((1 + 1 / (8 * Real.log L)) * E) q (R₂.nbhd (3 * L ^ (1 / 4 : ℝ))) (u k) :=
      Spc.isState_mono Em u_nb le_rfl hL0.le le_rfl le_rfl fun w z ⟨y, hy, hzy⟩ =>
        ⟨y, hR₁₂ w hy, le_trans hzy (by linarith)⟩
    have s1 := hse L (fG P L k) I I R₁ (fN P L k I) (fN P L k I) Ψ 1 q _ (u k) le_rfl (by linarith) hfit h𝒩 h𝒩 hΨ hΨ hB₁ hT₁ hRch hE' u_nb1 u_cel7
    have s2 := hse L (fG P L k) I I R₂ (fN P L k I) (fN P L k I) Ψ 1 q _ (u k) le_rfl (by linarith) hfit h𝒩 h𝒩 hΨ hΨ hB₂ hT₂ hRch hE' u_nb2 u_cel7
    rw [hpow2, mul_one] at s1 s2
    rw [norm_sub_rev] at s2
    exact (norm_sub_le_norm_sub_add_norm_sub _ (opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) Ψ (u k)) _).trans ((add_le_add s1 s2).trans_eq (by ring))
  set r_err := x - ∑ k ∈ Finset.range P.grids, u k
  have n1 : ‖opSum Em 𝒟 L R₁ Ψ r_err‖ ≤ C_sn * (q * L ^ (-2 : ℝ)) := by
    refine (hsn L I I R₁ Ψ 1 le_rfl hself hΨ hB₁ hT₁ r_err).trans ?_
    rw [hpow2] at hexp
    calc C_sn * 1 * L ^ (1 / 50 : ℝ) * ‖r_err‖ ≤ C_sn * L ^ (1 / 50 : ℝ) * (q * Real.exp (-(c_f * L ^ (1 / 20 : ℝ)))) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hu (by positivity)
      _ = C_sn * (q * (L ^ (1 / 50 : ℝ) * Real.exp (-(c_f * L ^ (1 / 20 : ℝ))))) := by ring
      _ ≤ C_sn * (q * L ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hq) hC_sn
  have n2 : ‖opSum Em 𝒟 L R₂ Ψ r_err‖ ≤ C_sn * (q * L ^ (-2 : ℝ)) := by
    refine (hsn L I I R₂ Ψ 1 le_rfl hself hΨ hB₂ hT₂ r_err).trans ?_
    rw [hpow2] at hexp
    calc C_sn * 1 * L ^ (1 / 50 : ℝ) * ‖r_err‖ ≤ C_sn * L ^ (1 / 50 : ℝ) * (q * Real.exp (-(c_f * L ^ (1 / 20 : ℝ)))) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hu (by positivity)
      _ = C_sn * (q * (L ^ (1 / 50 : ℝ) * Real.exp (-(c_f * L ^ (1 / 20 : ℝ))))) := by ring
      _ ≤ C_sn * (q * L ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hq) hC_sn
  have e : opGrid Em 𝒟 L R₁ Ψ x - opGrid Em 𝒟 L R₂ Ψ x =
      (opGrid Em 𝒟 L R₁ Ψ x - opSum Em 𝒟 L R₁ Ψ x) - (opGrid Em 𝒟 L R₂ Ψ x - opSum Em 𝒟 L R₂ Ψ x) +
      (opSum Em 𝒟 L R₁ Ψ r_err - opSum Em 𝒟 L R₂ Ψ r_err) +
      ∑ k ∈ Finset.range P.grids, (opSum Em 𝒟 L R₁ Ψ (u k) - opSum Em 𝒟 L R₂ Ψ (u k)) := by
    simp only [r_err, map_sub, map_sum, Finset.sum_sub_distrib]; abel
  rw [e]
  have n3 : ‖∑ k ∈ Finset.range P.grids, (opSum Em 𝒟 L R₁ Ψ (u k) - opSum Em 𝒟 L R₂ Ψ (u k))‖ ≤ P.grids * (2 * C_se * (q * L ^ (-2 : ℝ))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc _ ≤ (C_gs * q * L ^ (-2 : ℝ) + C_gs * q * L ^ (-2 : ℝ)) + (C_sn * (q * L ^ (-2 : ℝ)) + C_sn * (q * L ^ (-2 : ℝ))) +
        P.grids * (2 * C_se * (q * L ^ (-2 : ℝ))) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add g1 g2)) ((norm_sub_le _ _).trans (add_le_add n1 n2)))) n3)
    _ = (2 * C_gs + 2 * C_sn + P.grids * (2 * C_se)) * (q * L ^ (-2 : ℝ)) := by ring

set_option maxHeartbeats 1600000 in
/-- **Comparing the commutator of `opGrid` on the ball with `opCut` on one fine grid**, for a vector near a state on the fine cells. -/
theorem cut_to_grid_comm (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (𝒟 : OpData P) (hEq : Asm.CutEq Em 𝒟 𝒟) (K' : ℕ → ℝ) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) (I : Idx) (Ψ : Sym I I) (q₀ E τ : ℝ) (j : Fin 2) (x r : T.Fam I),
      IsSym P K' L 1 Ψ → |τ| ≤ 1 → E ≤ 1003 / 1000 * P.Y →
      IsState Em c₀ L E q₀ (cellReg (fG P L k) (fN P L k I) (L ^ (1 / 3 : ℝ) / 2)) r →
      ‖x - r‖ ≤ q₀ * L ^ (-3 : ℝ) →
        ‖(opGrid Em 𝒟 L (Reg.nbhd (L ^ (1 / 4 : ℝ)) (ballReg P L I)) Ψ (T.boostStep I j L τ x) -
            T.boostStep I j L τ (opGrid Em 𝒟 L (ballReg P L I) Ψ x)) -
          (opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) Ψ (T.boostStep I j L τ x) -
            T.boostStep I j L τ (opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) Ψ x))‖ ≤ C * (q₀ * L ^ (-2 : ℝ)) := by
  obtain ⟨c_b, hc_b, L_b, hbst⟩ := Spc.boost_state Em hIn hω hm 𝒟 c₀ hc₀
  obtain ⟨C_gn, hC_gn, hgn⟩ := Asm.grid_norm₀ Em 𝒟 hIn hω hm K'
  obtain ⟨C_ap, L_ap, hap⟩ := opCut_apply Em 𝒟 hIn hω hm K'
  obtain ⟨C_gs1, hC_gs1, hgs1⟩ := Asm.grid_sum Em 𝒟 hIn hω hm K' hc₀ 2
  obtain ⟨C_se1, hC_se1, hse1⟩ := Asm.sum_eq Em 𝒟 hIn hω hm hEq K' hc₀ 2
  obtain ⟨C_gs2, hC_gs2, hgs2⟩ := Asm.grid_sum Em 𝒟 hIn hω hm K' hc_b 2
  obtain ⟨C_se2, hC_se2, hse2⟩ := Asm.sum_eq Em 𝒟 hIn hω hm hEq K' hc_b 2
  obtain ⟨L_tb, htb⟩ := Tame.of_ball P 𝒟.reach (Asm.reach_pos 𝒟).le
  refine ⟨2 * (C_gn + |C_ap|) + (C_gs1 + C_se1) + (C_gs2 + C_se2), by positivity, ?_⟩
  filter_upwards [ev_grid P 𝒟, fine_at P 𝒟.ε₁_pos, eventually_ge_atTop L_b, hgn, eventually_ge_atTop L_ap, hgs1, hse1, hgs2, hse2, eventually_ge_atTop L_tb, Asm.tgt_ok 𝒟, Asm.self_exp]
    with L hev hfa hLb hgn hLap hgs1 hse1 hgs2 hse2 hLtb htgt hself
  obtain ⟨hL1, _, hneg, _, hexp2, h843⟩ := hev
  intro k I Ψ q₀ E τ j x r hΨ hτ hE hr hxr
  have hL0 : 0 < L := by linarith
  have hY0 : 0 < P.Y := Steps.Y_pos P
  have hq₀ : 0 ≤ q₀ := (norm_nonneg _).trans hr.norm
  have hpow2 : L ^ (-((2 : ℕ) : ℝ)) = L ^ (-2 : ℝ) := by norm_num
  have hp32 := pow_three_two hL1
  have h30 : 0 ≤ L ^ (1 / 3 : ℝ) := by positivity
  have h40 : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
  have h50 : 0 ≤ L ^ (1 / 50 : ℝ) := by positivity
  set B₀ := ballReg P L I
  set B₀' := Reg.nbhd (L ^ (1 / 4 : ℝ)) B₀
  set 𝒯 := fG P L k
  set 𝒩 := fN P L k I
  set V := T.boostStep I j L τ
  have hB₀_exp : ∀ w, B₀ w ⊆ {z | dist z.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := fun w z hz =>
    le_trans hz (le_trans (le_add_of_nonneg_right (by positivity)) hexp2)
  have hB₀'_exp : ∀ w, B₀' w ⊆ {z | dist z.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := fun w z hz => by
    have h1 : dist z.2 0 ≤ L ^ (1 / 4 : ℝ) + L ^ (1 + 2 * P.δ) := nbhd_ball_sub (fun _ => subset_rfl) w hz
    exact le_trans h1 (le_trans (by linarith : L ^ (1 / 4 : ℝ) + L ^ (1 + 2 * P.δ) ≤ L ^ (1 + 2 * P.δ) + 4 * L ^ (1 / 4 : ℝ)) hexp2)
  have hB₀_balls : ∀ w, Asm.InBalls (Asm.Rb L) (B₀ w) := (show IsCell L B₀ from fun w => ⟨fun _ => 0, hB₀_exp w⟩).balls hL0.le
  have hB₀'_balls : ∀ w, Asm.InBalls (Asm.Rb L) (B₀' w) := (show IsCell L B₀' from fun w => ⟨fun _ => 0, hB₀'_exp w⟩).balls hL0.le
  have hT₀ : Asm.TgtOK 𝒟 L L B₀ Ψ := htgt L le_rfl I I B₀ Ψ hΨ.occupied ((htb L hLtb I I B₀ Ψ hB₀_exp).two le_rfl hL1)
  have hT₀' : Asm.TgtOK 𝒟 L L B₀' Ψ := htgt L le_rfl I I B₀' Ψ hΨ.occupied ((htb L hLtb I I B₀' Ψ hB₀'_exp).two le_rfl hL1)
  have hfit : CutFine 𝒯 𝒟.ε₁ L L := Spc.Fits_mono (hfa.fits k) hfa.cut le_rfl
  have h𝒩 : Short L 𝒩 := hfa.short k I
  have hRch : Reach 𝒟 𝒯 L 𝒩 𝒩 Ψ := fine_reach 𝒟 hΨ k
  -- norms of the operators on `x - r`
  have nG₀ : ∀ y, ‖opGrid Em 𝒟 L B₀ Ψ y‖ ≤ C_gn * L ^ (1 / 50 : ℝ) * ‖y‖ := fun y => by simpa using hgn I I B₀ Ψ 1 hΨ hB₀_balls hT₀ y
  have nG₀' : ∀ y, ‖opGrid Em 𝒟 L B₀' Ψ y‖ ≤ C_gn * L ^ (1 / 50 : ℝ) * ‖y‖ := fun y => by simpa using hgn I I B₀' Ψ 1 hΨ hB₀'_balls hT₀' y
  have nC : ∀ y, ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ y‖ ≤ |C_ap| * L ^ (1 / 50 : ℝ) * ‖y‖ := fun y => by
    have hop : ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ‖ ≤ |C_ap| * L ^ (1 / 50 : ℝ) :=
      (hap L hLap L 𝒯 I I 𝒩 𝒩 Ψ 1 le_rfl hself hfit h𝒩 h𝒩 hΨ).1.trans (by
        rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    exact (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ).le_of_opNorm_le hop y
  set d := x - r
  have hVd : ‖V d‖ ≤ q₀ * L ^ (-3 : ℝ) := by rw [Spc.boostStep_norm I j hL0]; exact hxr
  have herr : ‖((opGrid Em 𝒟 L B₀' Ψ (V x) - V (opGrid Em 𝒟 L B₀ Ψ x)) - (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ (V x) - V (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ x))) -
      ((opGrid Em 𝒟 L B₀' Ψ (V r) - V (opGrid Em 𝒟 L B₀ Ψ r)) - (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ (V r) - V (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ r)))‖ ≤
        2 * (C_gn + |C_ap|) * (q₀ * L ^ (-2 : ℝ)) := by
    have ed : ((opGrid Em 𝒟 L B₀' Ψ (V x) - V (opGrid Em 𝒟 L B₀ Ψ x)) - (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ (V x) - V (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ x))) -
        ((opGrid Em 𝒟 L B₀' Ψ (V r) - V (opGrid Em 𝒟 L B₀ Ψ r)) - (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ (V r) - V (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ r))) =
        (opGrid Em 𝒟 L B₀' Ψ (V d) - opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ (V d)) - (V (opGrid Em 𝒟 L B₀ Ψ d) - V (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ d)) := by
      simp only [d, map_sub]; abel
    rw [ed]
    have hgnap0 : 0 ≤ (C_gn + |C_ap|) * L ^ (1 / 50 : ℝ) := mul_nonneg (add_nonneg hC_gn (abs_nonneg _)) h50
    have b1 : ‖opGrid Em 𝒟 L B₀' Ψ (V d) - opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ (V d)‖ ≤ (C_gn + |C_ap|) * L ^ (1 / 50 : ℝ) * (q₀ * L ^ (-3 : ℝ)) := by
      refine (norm_sub_le _ _).trans ((add_le_add (nG₀' _) (nC _)).trans ?_)
      rw [← add_mul, ← add_mul]; exact mul_le_mul_of_nonneg_left hVd hgnap0
    have b2 : ‖V (opGrid Em 𝒟 L B₀ Ψ d) - V (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ d)‖ ≤ (C_gn + |C_ap|) * L ^ (1 / 50 : ℝ) * (q₀ * L ^ (-3 : ℝ)) := by
      rw [← map_sub, Spc.boostStep_norm I j hL0]
      refine (norm_sub_le _ _).trans ((add_le_add (nG₀ _) (nC _)).trans ?_)
      rw [← add_mul, ← add_mul]; exact mul_le_mul_of_nonneg_left hxr hgnap0
    refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans ?_)
    calc (C_gn + |C_ap|) * L ^ (1 / 50 : ℝ) * (q₀ * L ^ (-3 : ℝ)) + (C_gn + |C_ap|) * L ^ (1 / 50 : ℝ) * (q₀ * L ^ (-3 : ℝ))
        = 2 * (C_gn + |C_ap|) * q₀ * (L ^ (1 / 50 : ℝ) * L ^ (-3 : ℝ)) := by ring
      _ ≤ 2 * (C_gn + |C_ap|) * q₀ * L ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hp32 (by positivity)
      _ = _ := by ring
  -- comparison on `r`
  have hC_sub : ∀ w, cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 2) w ⊆ B₀ w :=
    cellReg_sub_ball (by positivity) (hfa.ball k I)
  have hr_B₀ : IsState Em c₀ L E q₀ B₀ r := Spc.isState_mono Em hr le_rfl hL0.le le_rfl le_rfl hC_sub
  have hr_nb : IsState Em c₀ L E q₀ (B₀.nbhd (3 * L ^ (1 / 4 : ℝ))) r :=
    Spc.isState_mono Em hr_B₀ le_rfl hL0.le le_rfl le_rfl fun w => Clus.subset_nbhd (by positivity) _
  have hr_cel7 : IsState Em c₀ L E q₀ (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 7)) r :=
    Spc.isState_mono Em hr le_rfl hL0.le le_rfl le_rfl fun w z ⟨c1, hc1, hc2⟩ =>
      ⟨c1, hc1, fun y hy => hc2 y (le_trans hy (by linarith))⟩
  have a1 := hgs1 I I B₀ Ψ 1 q₀ E r hΨ hB₀_balls hT₀ (by linarith) hr_B₀
  have a2 := hse1 L 𝒯 I I B₀ 𝒩 𝒩 Ψ 1 q₀ E r le_rfl (by linarith) hfit h𝒩 h𝒩 hΨ hΨ hB₀_balls hT₀ hRch (by linarith) hr_nb hr_cel7
  rw [hpow2, mul_one] at a1 a2
  have h_on_r : ‖V (opGrid Em 𝒟 L B₀ Ψ r) - V (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ r)‖ ≤ (C_gs1 + C_se1) * (q₀ * L ^ (-2 : ℝ)) := by
    rw [← map_sub, Spc.boostStep_norm I j hL0]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (opSum Em 𝒟 L B₀ Ψ r) _).trans ((add_le_add a1 a2).trans_eq (by ring))
  -- comparison on `V r`
  have hVr := hbst L hLb I (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 2)) r E q₀ τ j hC_sub (by linarith) hτ hr
  have hEV : (1 + L ^ (-(1 / 2) : ℝ)) * E ≤ 201 / 200 * P.Y := by
    have h0 : 0 ≤ 1 + L ^ (-(1 / 2) : ℝ) := by positivity
    exact le_trans (mul_le_mul_of_nonneg_left hE h0)
      (le_trans (mul_le_mul_of_nonneg_right (by linarith : 1 + L ^ (-(1 / 2) : ℝ) ≤ 1001 / 1000) (by positivity)) (by linarith))
  have hVr_B₀' : IsState Em c_b L ((1 + L ^ (-(1 / 2) : ℝ)) * E) q₀ B₀' (V r) :=
    Spc.isState_mono Em hVr le_rfl hL0.le le_rfl le_rfl fun w z ⟨y, hy, hzy⟩ => ⟨y, hC_sub w hy, hzy⟩
  have hVr_nb : IsState Em c_b L ((1 + L ^ (-(1 / 2) : ℝ)) * E) q₀ (B₀'.nbhd (3 * L ^ (1 / 4 : ℝ))) (V r) :=
    Spc.isState_mono Em hVr_B₀' le_rfl hL0.le le_rfl le_rfl fun w => Clus.subset_nbhd (by positivity) _
  have hVr_cel7 : IsState Em c_b L ((1 + L ^ (-(1 / 2) : ℝ)) * E) q₀ (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 7)) (V r) :=
    Spc.isState_mono Em hVr le_rfl hL0.le le_rfl le_rfl (Asm.cellReg_nbhd 𝒩 (by linarith))
  have b1 := hgs2 I I B₀' Ψ 1 q₀ _ (V r) hΨ hB₀'_balls hT₀' hEV hVr_B₀'
  have b2 := hse2 L 𝒯 I I B₀' 𝒩 𝒩 Ψ 1 q₀ _ (V r) le_rfl (by linarith) hfit h𝒩 h𝒩 hΨ hΨ hB₀'_balls hT₀' hRch (hEV.trans (by linarith)) hVr_nb hVr_cel7
  rw [hpow2, mul_one] at b1 b2
  have h_on_Vr : ‖opGrid Em 𝒟 L B₀' Ψ (V r) - opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ (V r)‖ ≤ (C_gs2 + C_se2) * (q₀ * L ^ (-2 : ℝ)) :=
    (norm_sub_le_norm_sub_add_norm_sub _ (opSum Em 𝒟 L B₀' Ψ (V r)) _).trans ((add_le_add b1 b2).trans_eq (by ring))
  -- combine
  set A_x := (opGrid Em 𝒟 L B₀' Ψ (V x) - V (opGrid Em 𝒟 L B₀ Ψ x)) - (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ (V x) - V (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ x))
  set A_r := (opGrid Em 𝒟 L B₀' Ψ (V r) - V (opGrid Em 𝒟 L B₀ Ψ r)) - (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ (V r) - V (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ r))
  have e_split : A_x = (A_x - A_r) + ((opGrid Em 𝒟 L B₀' Ψ (V r) - opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ (V r)) - (V (opGrid Em 𝒟 L B₀ Ψ r) - V (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ r))) := by
    simp only [A_r]; abel
  rw [e_split]
  calc _ ≤ 2 * (C_gn + |C_ap|) * (q₀ * L ^ (-2 : ℝ)) + ((C_gs2 + C_se2) * (q₀ * L ^ (-2 : ℝ)) + (C_gs1 + C_se1) * (q₀ * L ^ (-2 : ℝ))) :=
        (norm_add_le _ _).trans (add_le_add herr ((norm_sub_le _ _).trans (add_le_add h_on_Vr h_on_r)))
    _ = (2 * (C_gn + |C_ap|) + (C_gs1 + C_se1) + (C_gs2 + C_se2)) * (q₀ * L ^ (-2 : ℝ)) := by ring

/-- **Commutator of `opGrid` on the ball for any state** localized in `L^{1 + 2 δ} / 4`. -/
theorem ball_comm_any (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) :
    ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → Asm.CutEq Em 𝒟 𝒟 → ∀ (K' : ℕ → ℝ), (∀ N, 1 ≤ K' N) → ∀ c_s > 0,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (I : Idx) (R_s : Reg I) (Ψ : Sym I I) (q_s Y_s τ : ℝ) (j : Fin 2) (s : T.Fam I),
        IsSym P K' L 1 Ψ → Flat P K' L 1 Ψ → (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ K' 0 * L) →
        |τ| ≤ 1 → (∀ w, R_s w ⊆ {z | dist z.2 0 ≤ L ^ (1 + 2 * P.δ) / 4}) → Y_s ≤ 1001 / 1000 * P.Y → IsState Em c_s L Y_s q_s R_s s →
          ‖opGrid Em 𝒟 L (Reg.nbhd (L ^ (1 / 4 : ℝ)) (ballReg P L I)) Ψ (T.boostStep I j L τ s) -
              T.boostStep I j L τ (opGrid Em 𝒟 L (ballReg P L I) Ψ s)‖ ≤ C * (L⁻¹ * q_s + q_s * L ^ (-2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hfine⟩ := cut_comm_fine Em hIn hω hm
  refine ⟨C₁, hC₁, fun 𝒟 h𝒟 hEq K' hK'1 c_s hc_s => ?_⟩
  obtain ⟨c_f, hc_f, L_f, hfsp⟩ := fine_split Em hIn hω hm 𝒟 c_s hc_s
  obtain ⟨C_cf, hC_cf, hcf⟩ := hfine 𝒟 h𝒟 K' hK'1 c_f hc_f
  obtain ⟨C_cg, hC_cg, hcg⟩ := cut_to_grid_comm Em hIn hω hm 𝒟 hEq K' c_f hc_f
  obtain ⟨C_gn, hC_gn, hgn⟩ := Asm.grid_norm₀ Em 𝒟 hIn hω hm K'
  obtain ⟨L_tb, htb⟩ := Tame.of_ball P 𝒟.reach (Asm.reach_pos 𝒟).le
  refine ⟨2 * C_gn + P.grids * (C_cg + C_cf), by positivity, ?_⟩
  filter_upwards [ev_grid P 𝒟, eventually_ge_atTop L_f, hcf, hcg, hgn, eventually_ge_atTop L_tb, Asm.tgt_ok 𝒟, Asm.exp_neg_pow 2 hc_f (1 / 50)]
    with L hev hLf hcf hcg hgn hLtb htgt hexp
  obtain ⟨hL1, hlog, _, _, hexp2, _⟩ := hev
  intro I R_s Ψ q_s Y_s τ j s hΨ hf hnear hτ hR_s hY_s hs
  have hL0 : 0 < L := by linarith
  have hY0 : 0 < P.Y := Steps.Y_pos P
  have hq_s : 0 ≤ q_s := (norm_nonneg _).trans hs.norm
  have hpow2 : L ^ (-((2 : ℕ) : ℝ)) = L ^ (-2 : ℝ) := by norm_num
  have h30 : 0 ≤ L ^ (1 / 3 : ℝ) := by positivity
  have h40 : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
  set B₀ := ballReg P L I
  set B₀' := Reg.nbhd (L ^ (1 / 4 : ℝ)) B₀
  set V := T.boostStep I j L τ
  set D₀ : T.Fam I →L[ℂ] T.Fam I := (opGrid Em 𝒟 L B₀' Ψ).comp V - V.comp (opGrid Em 𝒟 L B₀ Ψ)
  have hB₀_exp : ∀ w, B₀ w ⊆ {z | dist z.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := fun w z hz =>
    le_trans hz (le_trans (le_add_of_nonneg_right (by positivity)) hexp2)
  have hB₀'_exp : ∀ w, B₀' w ⊆ {z | dist z.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := fun w z hz => by
    have h1 : dist z.2 0 ≤ L ^ (1 / 4 : ℝ) + L ^ (1 + 2 * P.δ) := nbhd_ball_sub (fun _ => subset_rfl) w hz
    exact le_trans h1 (le_trans (by linarith : L ^ (1 / 4 : ℝ) + L ^ (1 + 2 * P.δ) ≤ L ^ (1 + 2 * P.δ) + 4 * L ^ (1 / 4 : ℝ)) hexp2)
  have hB₀_balls : ∀ w, Asm.InBalls (Asm.Rb L) (B₀ w) := (show IsCell L B₀ from fun w => ⟨fun _ => 0, hB₀_exp w⟩).balls hL0.le
  have hB₀'_balls : ∀ w, Asm.InBalls (Asm.Rb L) (B₀' w) := (show IsCell L B₀' from fun w => ⟨fun _ => 0, hB₀'_exp w⟩).balls hL0.le
  have hT₀ : Asm.TgtOK 𝒟 L L B₀ Ψ := htgt L le_rfl I I B₀ Ψ hΨ.occupied ((htb L hLtb I I B₀ Ψ hB₀_exp).two le_rfl hL1)
  have hT₀' : Asm.TgtOK 𝒟 L L B₀' Ψ := htgt L le_rfl I I B₀' Ψ hΨ.occupied ((htb L hLtb I I B₀' Ψ hB₀'_exp).two le_rfl hL1)
  have nD₀ : ∀ x, ‖D₀ x‖ ≤ 2 * C_gn * L ^ (1 / 50 : ℝ) * ‖x‖ := fun x => by
    change ‖opGrid Em 𝒟 L B₀' Ψ (V x) - V (opGrid Em 𝒟 L B₀ Ψ x)‖ ≤ _
    have g1 : ‖opGrid Em 𝒟 L B₀' Ψ (V x)‖ ≤ C_gn * L ^ (1 / 50 : ℝ) * ‖x‖ := by
      have := hgn I I B₀' Ψ 1 hΨ hB₀'_balls hT₀' (V x)
      rw [mul_one, Spc.boostStep_norm I j hL0] at this; exact this
    have g2 : ‖V (opGrid Em 𝒟 L B₀ Ψ x)‖ ≤ C_gn * L ^ (1 / 50 : ℝ) * ‖x‖ := by
      rw [Spc.boostStep_norm I j hL0]
      have := hgn I I B₀ Ψ 1 hΨ hB₀_balls hT₀ x
      rwa [mul_one] at this
    exact (norm_sub_le _ _).trans ((add_le_add g1 g2).trans_eq (by ring))
  obtain ⟨u, hu, hu'⟩ := hfsp L hLf I R_s s Y_s q_s hR_s (by linarith) hs
  have hd : 1 / (8 * Real.log L) ≤ 1 / 8000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd0 : 0 < 1 + 1 / (8 * Real.log L) := by positivity
  have hE' : (1 + 1 / (8 * Real.log L)) * Y_s ≤ 1002 / 1000 * P.Y :=
    le_trans (mul_le_mul_of_nonneg_left hY_s hd0.le)
      (le_trans (mul_le_mul_of_nonneg_right (by linarith : 1 + 1 / (8 * Real.log L) ≤ 8001 / 8000) (by positivity)) (by linarith))
  set S := L⁻¹ * q_s + q_s * L ^ (-2 : ℝ)
  have hq2S : q_s * L ^ (-2 : ℝ) ≤ S := le_add_of_nonneg_left (by positivity)
  have hterm : ∀ k ∈ Finset.range P.grids, ‖D₀ (u k)‖ ≤ (C_cg + C_cf) * S := by
    intro k hk
    obtain ⟨u_cel, _⟩ := hu' k (Finset.mem_range.1 hk)
    have u_cel2 : IsState Em c_f L ((1 + 1 / (8 * Real.log L)) * Y_s) q_s (cellReg (fG P L k) (fN P L k I) (L ^ (1 / 3 : ℝ) / 2)) (u k) :=
      Spc.isState_mono Em u_cel le_rfl hL0.le le_rfl le_rfl fun w z ⟨c0, hc1, hc2⟩ =>
        ⟨c0, hc1, fun y hy => hc2 y (le_trans hy (by linarith))⟩
    have u_cel6 : IsState Em c_f L ((1 + 1 / (8 * Real.log L)) * Y_s) q_s (cellReg (fG P L k) (fN P L k I) (L ^ (1 / 3 : ℝ) / 6)) (u k) :=
      Spc.isState_mono Em u_cel le_rfl hL0.le le_rfl le_rfl fun w z ⟨c0, hc1, hc2⟩ =>
        ⟨c0, hc1, fun y hy => hc2 y (le_trans hy (by linarith))⟩
    have a1 := hcg k I Ψ q_s _ τ j (u k) (u k) hΨ hτ (le_trans hE' (by linarith)) u_cel2 (by rw [sub_self, norm_zero]; positivity)
    have a2 := (hcf k I Ψ q_s _ τ j (u k) hΨ hf hnear hτ (le_trans hE' (by linarith)) u_cel6).1
    set C_uk := opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) Ψ (V (u k)) - V (opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) Ψ (u k))
    have e_uk : D₀ (u k) = (D₀ (u k) - C_uk) + C_uk := by abel
    rw [e_uk]
    calc _ ≤ C_cg * (q_s * L ^ (-2 : ℝ)) + C_cf * S := (norm_add_le _ _).trans (add_le_add a1 a2)
      _ ≤ C_cg * S + C_cf * S := add_le_add (mul_le_mul_of_nonneg_left hq2S hC_cg) le_rfl
      _ = (C_cg + C_cf) * S := by ring
  have herr : ‖D₀ (s - ∑ k ∈ Finset.range P.grids, u k)‖ ≤ 2 * C_gn * S := by
    rw [hpow2] at hexp
    refine (nD₀ _).trans ?_
    calc 2 * C_gn * L ^ (1 / 50 : ℝ) * ‖s - ∑ k ∈ Finset.range P.grids, u k‖
        ≤ 2 * C_gn * L ^ (1 / 50 : ℝ) * (q_s * Real.exp (-(c_f * L ^ (1 / 20 : ℝ)))) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = 2 * C_gn * (q_s * (L ^ (1 / 50 : ℝ) * Real.exp (-(c_f * L ^ (1 / 20 : ℝ))))) := by ring
      _ ≤ 2 * C_gn * (q_s * L ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hq_s) (by positivity)
      _ ≤ 2 * C_gn * S := mul_le_mul_of_nonneg_left hq2S (by positivity)
  have e_s : D₀ s = D₀ (s - ∑ k ∈ Finset.range P.grids, u k) + ∑ k ∈ Finset.range P.grids, D₀ (u k) := by
    rw [map_sub, map_sum]; abel
  change ‖D₀ s‖ ≤ _
  rw [e_s]
  have hsum : ‖∑ k ∈ Finset.range P.grids, D₀ (u k)‖ ≤ P.grids * ((C_cg + C_cf) * S) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc _ ≤ 2 * C_gn * S + P.grids * ((C_cg + C_cf) * S) := (norm_add_le _ _).trans (add_le_add herr hsum)
    _ = (2 * C_gn + P.grids * (C_cg + C_cf)) * S := by ring

set_option maxHeartbeats 1600000 in
/-- **Commutator of `opGrid` on the ball for the image of `1 - ξ`**, where `Ψ` is locally constant on the support of `1 - ξ`. -/
theorem ball_comm_disj (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) :
    ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → Asm.CutEq Em 𝒟 𝒟 → ∀ (K' : ℕ → ℝ), (∀ N, 1 ≤ K' N) → ∀ c > 0,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (I : Idx) (B : Reg I) (Ψ : Sym I I)
        (ξ : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) (q Y₀ τ : ℝ) (j : Fin 2) (v : T.Fam I),
        IsSym P K' L 1 Ψ → Flat P K' L 1 Ψ → (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ K' 0 * L) →
        IsSym P K' L 1 (Sym.diag fun w n o l => 1 - ξ w n o l) → Flat P K' L 1 (Sym.diag fun w n o l => 1 - ξ w n o l) →
        (∀ w z n o t l, Room P.m P.Y (1 / 6) l → (∀ᶠ l' in nhds l, Ψ w z n o t l' = Ψ w z n o t l) ∨ ∀ᶠ l' in nhds l, ξ w n o l' = 1) →
        |τ| ≤ 1 → (∀ w, B w ⊆ {z | dist z.2 0 ≤ 2 * L ^ (1 + P.δ)}) → 0 ≤ Y₀ → Y₀ ≤ P.Y → IsState Em c L Y₀ q B v →
          ‖opGrid Em 𝒟 L (Reg.nbhd (L ^ (1 / 4 : ℝ)) (ballReg P L I)) Ψ
              (T.boostStep I j L τ (opGrid Em 𝒟 L B (Sym.diag fun w n o l => 1 - ξ w n o l) v)) -
            T.boostStep I j L τ (opGrid Em 𝒟 L (ballReg P L I) Ψ
              (opGrid Em 𝒟 L B (Sym.diag fun w n o l => 1 - ξ w n o l) v))‖ ≤ C * (q * L ^ (-2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hfine⟩ := cut_comm_fine Em hIn hω hm
  refine ⟨C₁, hC₁, fun 𝒟 h𝒟 hEq K' hK'1 c hc => ?_⟩
  obtain ⟨c_f, hc_f, L_f, hfsp⟩ := fine_split Em hIn hω hm 𝒟 c hc
  obtain ⟨C_cf, hC_cf, hcf⟩ := hfine 𝒟 h𝒟 K' hK'1 c_f hc_f
  obtain ⟨c_st, hc_st, hcst⟩ := opCut_state Em 𝒟 hIn hω hm K' c_f hc_f
  obtain ⟨C_st, L_st, hcst⟩ := hcst 3
  obtain ⟨C_cg, hC_cg, hcg⟩ := cut_to_grid_comm Em hIn hω hm 𝒟 hEq K' c_st hc_st
  obtain ⟨C_gs, hC_gs, hgs⟩ := Asm.grid_sum Em 𝒟 hIn hω hm K' hc 3
  obtain ⟨C_sn, hC_sn, hsn⟩ := Asm.opSum_norm₀ Em 𝒟 hIn hω hm K'
  obtain ⟨C_se, hC_se, hse⟩ := Asm.sum_eq Em 𝒟 hIn hω hm hEq K' hc_f 3
  obtain ⟨C_gn, hC_gn, hgn⟩ := Asm.grid_norm₀ Em 𝒟 hIn hω hm K'
  obtain ⟨L_tb, htb⟩ := Tame.of_ball P 𝒟.reach (Asm.reach_pos 𝒟).le
  set M_z : ℝ := C_gs + C_sn + P.grids * C_se
  set C_tot : ℝ := 2 * C_gn * M_z + P.grids * (C_cg * (|C_st| + 1) + C_cf)
  refine ⟨C_tot, by positivity, ?_⟩
  filter_upwards [ev_grid P 𝒟, fine_at P 𝒟.ε₁_pos, eventually_ge_atTop L_f, hcf, eventually_ge_atTop L_st, hcg, hgs, hsn, hse, hgn, eventually_ge_atTop L_tb, Asm.tgt_ok 𝒟, Asm.self_exp, Asm.exp_neg_pow 3 hc_f (1 / 50)]
    with L hev hfa hLf hcf hLst hcg hgs hsn hse hgn hLtb htgt hself hexp
  obtain ⟨hL1, hlog, _, hB_qtr, hexp2, h843⟩ := hev
  intro I B Ψ ξ q Y₀ τ j v hΨ hf hnear hΘ₂ hfΘ₂ hdis hτ hB hY₀0 hYP hv
  have hL0 : 0 < L := by linarith
  have hY0 : 0 < P.Y := Steps.Y_pos P
  have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
  have hpow3 : L ^ (-((3 : ℕ) : ℝ)) = L ^ (-3 : ℝ) := by norm_num
  have hp32 := pow_three_two hL1
  set Θ₂ := Sym.diag fun w n o l => 1 - ξ w n o l
  set z₂ := opGrid Em 𝒟 L B Θ₂ v
  set B₀ := ballReg P L I
  set B₀' := Reg.nbhd (L ^ (1 / 4 : ℝ)) B₀
  set V := T.boostStep I j L τ
  set D₀ : T.Fam I →L[ℂ] T.Fam I := (opGrid Em 𝒟 L B₀' Ψ).comp V - V.comp (opGrid Em 𝒟 L B₀ Ψ)
  have hreach0 : 0 ≤ 𝒟.reach * L := mul_nonneg (Asm.reach_pos 𝒟).le hL0.le
  have h30 : 0 ≤ L ^ (1 / 3 : ℝ) := by positivity
  have h40 : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
  have hδ0 : 0 ≤ L ^ (1 + 2 * P.δ) := by positivity
  have hB_sub4 : ∀ w, B w ⊆ {z | dist z.2 0 ≤ L ^ (1 + 2 * P.δ) / 4} := fun w z hz =>
    show dist z.2 0 ≤ L ^ (1 + 2 * P.δ) / 4 from le_trans (hB w hz) (by linarith)
  have hB_exp : ∀ w, B w ⊆ {z | dist z.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := fun w z hz =>
    show dist z.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) from le_trans (hB_sub4 w hz) (by linarith)
  have hB₀_exp : ∀ w, B₀ w ⊆ {z | dist z.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := fun w z hz =>
    le_trans hz (le_trans (le_add_of_nonneg_right (by positivity)) hexp2)
  have hB₀'_exp : ∀ w, B₀' w ⊆ {z | dist z.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := fun w z hz => by
    have h1 : dist z.2 0 ≤ L ^ (1 / 4 : ℝ) + L ^ (1 + 2 * P.δ) := nbhd_ball_sub (fun _ => subset_rfl) w hz
    exact le_trans h1 (le_trans (by linarith : L ^ (1 / 4 : ℝ) + L ^ (1 + 2 * P.δ) ≤ L ^ (1 + 2 * P.δ) + 4 * L ^ (1 / 4 : ℝ)) hexp2)
  have hB_balls : ∀ w, Asm.InBalls (Asm.Rb L) (B w) := (show IsCell L B from fun w => ⟨fun _ => 0, hB_exp w⟩).balls hL0.le
  have hB₀_balls : ∀ w, Asm.InBalls (Asm.Rb L) (B₀ w) := (show IsCell L B₀ from fun w => ⟨fun _ => 0, hB₀_exp w⟩).balls hL0.le
  have hB₀'_balls : ∀ w, Asm.InBalls (Asm.Rb L) (B₀' w) := (show IsCell L B₀' from fun w => ⟨fun _ => 0, hB₀'_exp w⟩).balls hL0.le
  have hTB : Asm.TgtOK 𝒟 L L B Θ₂ := htgt L le_rfl I I B Θ₂ hΘ₂.occupied ((htb L hLtb I I B Θ₂ hB_exp).two le_rfl hL1)
  have hT₀ : Asm.TgtOK 𝒟 L L B₀ Ψ := htgt L le_rfl I I B₀ Ψ hΨ.occupied ((htb L hLtb I I B₀ Ψ hB₀_exp).two le_rfl hL1)
  have hT₀' : Asm.TgtOK 𝒟 L L B₀' Ψ := htgt L le_rfl I I B₀' Ψ hΨ.occupied ((htb L hLtb I I B₀' Ψ hB₀'_exp).two le_rfl hL1)
  have nD₀ : ∀ x, ‖D₀ x‖ ≤ 2 * C_gn * L ^ (1 / 50 : ℝ) * ‖x‖ := fun x => by
    change ‖opGrid Em 𝒟 L B₀' Ψ (V x) - V (opGrid Em 𝒟 L B₀ Ψ x)‖ ≤ _
    have g1 : ‖opGrid Em 𝒟 L B₀' Ψ (V x)‖ ≤ C_gn * L ^ (1 / 50 : ℝ) * ‖x‖ := by
      have := hgn I I B₀' Ψ 1 hΨ hB₀'_balls hT₀' (V x)
      rw [mul_one, Spc.boostStep_norm I j hL0] at this; exact this
    have g2 : ‖V (opGrid Em 𝒟 L B₀ Ψ x)‖ ≤ C_gn * L ^ (1 / 50 : ℝ) * ‖x‖ := by
      rw [Spc.boostStep_norm I j hL0]
      have := hgn I I B₀ Ψ 1 hΨ hB₀_balls hT₀ x
      rwa [mul_one] at this
    exact (norm_sub_le _ _).trans ((add_le_add g1 g2).trans_eq (by ring))
  -- split `v` on the fine grids
  obtain ⟨u, hu, hu'⟩ := hfsp L hLf I B v Y₀ q hB_sub4 (by linarith) hv
  set E₁ := (1 + 1 / (8 * Real.log L)) * Y₀
  have hd8 : 1 / (8 * Real.log L) ≤ 1 / 8000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd2 : 1 / (2 * Real.log L) ≤ 1 / 2000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hE₁0 : 0 ≤ E₁ := by positivity
  have hE₁ : E₁ ≤ 1001 / 1000 * P.Y :=
    le_trans (mul_le_mul_of_nonneg_left hYP (by positivity))
      (le_trans (mul_le_mul_of_nonneg_right (by linarith : 1 + 1 / (8 * Real.log L) ≤ 1001 / 1000) hY0.le) (by linarith))
  have hE₂ : (1 + 1 / (2 * Real.log L)) * E₁ ≤ 1003 / 1000 * P.Y :=
    le_trans (mul_le_mul_of_nonneg_left hE₁ (by positivity))
      (le_trans (mul_le_mul_of_nonneg_right (by linarith : 1 + 1 / (2 * Real.log L) ≤ 2001 / 2000) (by positivity)) (by linarith))
  set w_k : ℕ → T.Fam I := fun k => opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) Θ₂ (u k)
  -- compare `z₂` with `∑ k, w_k`
  have hz_gs := hgs I I B Θ₂ 1 q Y₀ v hΘ₂ hB_balls hTB (by linarith) hv
  rw [hpow3, mul_one] at hz_gs
  have hz_sn : ‖opSum Em 𝒟 L B Θ₂ (v - ∑ k ∈ Finset.range P.grids, u k)‖ ≤ C_sn * (q * L ^ (-3 : ℝ)) := by
    rw [hpow3] at hexp
    refine (hsn L I I B Θ₂ 1 le_rfl hself hΘ₂ hB_balls hTB _).trans ?_
    calc C_sn * 1 * L ^ (1 / 50 : ℝ) * ‖v - ∑ k ∈ Finset.range P.grids, u k‖
        ≤ C_sn * L ^ (1 / 50 : ℝ) * (q * Real.exp (-(c_f * L ^ (1 / 20 : ℝ)))) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hu (by positivity)
      _ = C_sn * (q * (L ^ (1 / 50 : ℝ) * Real.exp (-(c_f * L ^ (1 / 20 : ℝ))))) := by ring
      _ ≤ C_sn * (q * L ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hq) hC_sn
  have hz_se : ∀ k ∈ Finset.range P.grids, ‖opSum Em 𝒟 L B Θ₂ (u k) - w_k k‖ ≤ C_se * (q * L ^ (-3 : ℝ)) := by
    intro k hk
    obtain ⟨u_cel, u_nb⟩ := hu' k (Finset.mem_range.1 hk)
    have hfit : CutFine (fG P L k) 𝒟.ε₁ L L := Spc.Fits_mono (hfa.fits k) hfa.cut le_rfl
    have h𝒩 : Short L (fN P L k I) := hfa.short k I
    have u_cel7 : IsState Em c_f L E₁ q (cellReg (fG P L k) (fN P L k I) (L ^ (1 / 3 : ℝ) / 7)) (u k) :=
      Spc.isState_mono Em u_cel le_rfl hL0.le le_rfl le_rfl fun w z ⟨c0, hc1, hc2⟩ =>
        ⟨c0, hc1, fun y hy => hc2 y (le_trans hy (by linarith))⟩
    have u_nb3 : IsState Em c_f L E₁ q (B.nbhd (3 * L ^ (1 / 4 : ℝ))) (u k) :=
      Spc.isState_mono Em u_nb le_rfl hL0.le le_rfl le_rfl fun w z ⟨y, hy, hzy⟩ =>
        ⟨y, hy, le_trans hzy (by linarith)⟩
    have s1 := hse L (fG P L k) I I B (fN P L k I) (fN P L k I) Θ₂ 1 q E₁ (u k) le_rfl (by linarith) hfit h𝒩 h𝒩 hΘ₂ hΘ₂ hB_balls hTB (fine_reach 𝒟 hΘ₂ k) (hE₁.trans (by linarith)) u_nb3 u_cel7
    rw [hpow3, mul_one] at s1
    exact s1.trans_eq (by ring)
  have hz₂_diff : ‖z₂ - ∑ k ∈ Finset.range P.grids, w_k k‖ ≤ M_z * (q * L ^ (-3 : ℝ)) := by
    have e_z : z₂ - ∑ k ∈ Finset.range P.grids, w_k k =
        (z₂ - opSum Em 𝒟 L B Θ₂ v) + opSum Em 𝒟 L B Θ₂ (v - ∑ k ∈ Finset.range P.grids, u k) +
        ∑ k ∈ Finset.range P.grids, (opSum Em 𝒟 L B Θ₂ (u k) - w_k k) := by
      simp only [z₂, map_sub, map_sum, Finset.sum_sub_distrib]; abel
    rw [e_z]
    have hsum : ‖∑ k ∈ Finset.range P.grids, (opSum Em 𝒟 L B Θ₂ (u k) - w_k k)‖ ≤ P.grids * (C_se * (q * L ^ (-3 : ℝ))) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hz_se).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc _ ≤ (C_gs * q * L ^ (-3 : ℝ) + C_sn * (q * L ^ (-3 : ℝ))) + P.grids * (C_se * (q * L ^ (-3 : ℝ))) :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hz_gs hz_sn)) hsum)
      _ = M_z * (q * L ^ (-3 : ℝ)) := by simp only [M_z]; ring
  have herr_z₂ : ‖D₀ (z₂ - ∑ k ∈ Finset.range P.grids, w_k k)‖ ≤ 2 * C_gn * M_z * (q * L ^ (-2 : ℝ)) := by
    refine (nD₀ _).trans ?_
    calc 2 * C_gn * L ^ (1 / 50 : ℝ) * ‖z₂ - ∑ k ∈ Finset.range P.grids, w_k k‖
        ≤ 2 * C_gn * L ^ (1 / 50 : ℝ) * (M_z * (q * L ^ (-3 : ℝ))) := mul_le_mul_of_nonneg_left hz₂_diff (by positivity)
      _ = 2 * C_gn * M_z * q * (L ^ (1 / 50 : ℝ) * L ^ (-3 : ℝ)) := by ring
      _ ≤ 2 * C_gn * M_z * q * L ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hp32 (by positivity)
      _ = _ := by ring
  -- bound `D₀ (w_k k)` for every `k < P.grids`
  have hterm : ∀ k ∈ Finset.range P.grids, ‖D₀ (w_k k)‖ ≤ (C_cg * (|C_st| + 1) + C_cf) * (q * L ^ (-2 : ℝ)) := by
    intro k hk
    obtain ⟨u_cel, _⟩ := hu' k (Finset.mem_range.1 hk)
    have hfit : CutFine (fG P L k) 𝒟.ε₁ L L := Spc.Fits_mono (hfa.fits k) hfa.cut le_rfl
    have h𝒩 : Short L (fN P L k I) := hfa.short k I
    have u_over : IsState Em c_f L E₁ q ((cellReg (fG P L k) (fN P L k I) (L ^ (1 / 3 : ℝ))).over Set.univ) (u k) :=
      Spc.isState_mono Em u_cel le_rfl hL0.le le_rfl le_rfl fun _ z hz => ⟨hz, trivial⟩
    obtain ⟨r_k, hr_k, hwr_k⟩ := hcst L hLst (fG P L k) I I (fN P L k I) (fN P L k I) Θ₂ 1 (L ^ (1 / 3 : ℝ)) q E₁ (u k) Set.univ hfit h𝒩 h𝒩 hΘ₂
      (by linarith) (le_trans hE₁ (by linarith)) u_over
    rw [hpow3, mul_one] at hwr_k
    have hr_k2 : IsState Em c_st L ((1 + 1 / (2 * Real.log L)) * E₁) ((|C_st| + 1) * q) (cellReg (fG P L k) (fN P L k I) (L ^ (1 / 3 : ℝ) / 2)) r_k :=
      Spc.isState_mono Em hr_k le_rfl hL0.le le_rfl
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_trans (le_abs_self C_st) (by linarith)) hq)
        fun w z ⟨⟨c0, hc1, hc2⟩, _⟩ => ⟨c0, hc1, fun y hy => hc2 y (le_trans hy (by linarith))⟩
    have hwr_k' : ‖w_k k - r_k‖ ≤ ((|C_st| + 1) * q) * L ^ (-3 : ℝ) :=
      hwr_k.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (le_abs_self C_st) (by linarith)) hq) (by positivity))
    have a1 := hcg k I Ψ ((|C_st| + 1) * q) _ τ j (w_k k) r_k hΨ hτ hE₂ hr_k2 hwr_k'
    have u_cel6 : IsState Em c_f L E₁ q (cellReg (fG P L k) (fN P L k I) (L ^ (1 / 3 : ℝ) / 6)) (u k) :=
      Spc.isState_mono Em u_cel le_rfl hL0.le le_rfl le_rfl fun w z ⟨c0, hc1, hc2⟩ =>
        ⟨c0, hc1, fun y hy => hc2 y (le_trans hy (by linarith))⟩
    have a2 := (hcf k I Ψ q E₁ τ j (u k) hΨ hf hnear hτ (hE₁.trans (by linarith)) u_cel6).2 ξ hΘ₂ hfΘ₂ hdis
    set C_wk := opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) Ψ (V (w_k k)) - V (opCut Em 𝒟 (fG P L k) L (fN P L k I) (fN P L k I) Ψ (w_k k))
    have e_wk : D₀ (w_k k) = (D₀ (w_k k) - C_wk) + C_wk := by abel
    rw [e_wk]
    calc _ ≤ C_cg * (((|C_st| + 1) * q) * L ^ (-2 : ℝ)) + C_cf * (q * L ^ (-2 : ℝ)) := (norm_add_le _ _).trans (add_le_add a1 a2)
      _ = (C_cg * (|C_st| + 1) + C_cf) * (q * L ^ (-2 : ℝ)) := by ring
  have e_z₂ : D₀ z₂ = D₀ (z₂ - ∑ k ∈ Finset.range P.grids, w_k k) + ∑ k ∈ Finset.range P.grids, D₀ (w_k k) := by
    rw [map_sub, map_sum]; abel
  change ‖D₀ z₂‖ ≤ _
  rw [e_z₂]
  have hsum : ‖∑ k ∈ Finset.range P.grids, D₀ (w_k k)‖ ≤ P.grids * ((C_cg * (|C_st| + 1) + C_cf) * (q * L ^ (-2 : ℝ))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc _ ≤ 2 * C_gn * M_z * (q * L ^ (-2 : ℝ)) + P.grids * ((C_cg * (|C_st| + 1) + C_cf) * (q * L ^ (-2 : ℝ))) :=
        (norm_add_le _ _).trans (add_le_add herr_z₂ hsum)
    _ = C_tot * (q * L ^ (-2 : ℝ)) := by simp only [C_tot]; ring

end grid

end IsingCompleteness.Bst

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

set_option maxHeartbeats 1600000 in
/-- **Commutators with small boosts.** `ξ` is one near the support of the gradient of `Ψ`. -/
theorem opGrid_boost_comm_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ →
  ∀ (K : ℕ → ℝ), ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (Ψ : Sym I I) (ξ : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) (B : Reg I) (v : T.Fam I) (Y' q τ : ℝ) (j : Fin 2), IsSym P K L 1 Ψ → Flat P K L 1 Ψ → IsSym P K L 1 (Sym.diag ξ) → Flat P K L 1 (Sym.diag ξ) → |τ| ≤ 1 →
    (∀ w, B w ⊆ {x | dist x.2 0 ≤ 2 * L ^ (1 + P.δ)}) → Y' ≤ P.Y → IsState Em c L Y' q B v →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ K 0 * L) →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → (∀ᶠ l' in nhds l, Ψ w z n o t l' = Ψ w z n o t l) ∨ ∀ᶠ l' in nhds l, ξ w n o l' = 1) →
      ‖opGrid Em 𝒟 L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) Ψ (T.boostStep I j L τ v) - T.boostStep I j L τ (opGrid Em 𝒟 L B Ψ v)‖ ≤ C / L * ‖opGrid Em 𝒟 L B (Sym.diag ξ) v‖ + C * q * L ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C_eq, hC_eq, heq_all⟩ := opCut_eq Em hIn hω
  obtain ⟨C_un, hC_un, hun_all⟩ := Spc.opGrid_unit Em hIn hω hm
  obtain ⟨C_any1, hC_any1, hany_all⟩ := Bst.ball_comm_any Em hIn hω hm
  obtain ⟨C_dis1, hC_dis1, hdis_all⟩ := Bst.ball_comm_disj Em hIn hω hm
  refine ⟨max (max (C_eq P) C_un) (max C_any1 C_dis1), (hC_eq P).trans ((le_max_left _ _).trans (le_max_left _ _)), fun 𝒟 h𝒟 K c hc => ?_⟩
  have hε := 𝒟.ε₁_pos
  have h𝒟_eq : C_eq P * 𝒟.ε₁ ≤ 𝒟.κ := le_trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hε.le) h𝒟
  have h𝒟_un : C_un * 𝒟.ε₁ ≤ 𝒟.κ := le_trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hε.le) h𝒟
  have h𝒟_any : C_any1 * 𝒟.ε₁ ≤ 𝒟.κ := le_trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε.le) h𝒟
  have h𝒟_dis : C_dis1 * 𝒟.ε₁ ≤ 𝒟.κ := le_trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε.le) h𝒟
  have hEq : Asm.CutEq Em 𝒟 𝒟 := fun K0 c0 hc0 N => heq_all P P hm hm 𝒟 𝒟 h𝒟_eq h𝒟_eq K0 c0 hc0 N
  set K' : ℕ → ℝ := fun N => 1 + |K N|
  have hK'1 : ∀ N, 1 ≤ K' N := fun N => by simp only [K']; linarith [abs_nonneg (K N)]
  have hKK' : ∀ N, K N ≤ K' N := fun N => by simp only [K']; linarith [le_abs_self (K N)]
  obtain ⟨c_bv, hc_bv, L_bv, hbst⟩ := Spc.boost_state Em hIn hω hm 𝒟 c hc
  obtain ⟨C_gb1, hC_gb1, hgb1⟩ := Bst.grid_eq_ball Em hIn hω hm 𝒟 hEq K' c hc
  obtain ⟨C_gb2, hC_gb2, hgb2⟩ := Bst.grid_eq_ball Em hIn hω hm 𝒟 hEq K' c_bv hc_bv
  obtain ⟨C_u, L_u, hC_u, hun⟩ := hun_all 𝒟 h𝒟_un c hc 3
  obtain ⟨c_loc, hc_loc, hloc⟩ := Asm.grid_localize Em 𝒟 hIn hω hm hEq K' hc
  obtain ⟨C_loc, L_loc, hloc⟩ := hloc 3
  obtain ⟨C_any, hC_any, hany⟩ := hany_all 𝒟 h𝒟_any hEq K' hK'1 (c_loc / 2) (half_pos hc_loc)
  obtain ⟨C_dis, hC_dis, hdisj⟩ := hdis_all 𝒟 h𝒟_dis hEq K' hK'1 c hc
  obtain ⟨C_gn, hC_gn, hgn⟩ := Asm.grid_norm₀ Em 𝒟 hIn hω hm K'
  obtain ⟨L_tb, htb⟩ := Tame.of_ball P 𝒟.reach (Asm.reach_pos 𝒟).le
  have hsh_ev : ∀ᶠ L : ℝ in atTop, Real.exp (-(c_loc / 2 * L ^ (1 / 20 : ℝ))) ≤ L ^ (-3 : ℝ) := by
    filter_upwards [Spc.asy_neg 0 3 (half_pos hc_loc) (by norm_num : (0 : ℝ) < 1 / 20)] with L h
    rwa [Real.rpow_zero, one_mul] at h
  obtain ⟨L₀, hall⟩ := eventually_atTop.1
    ((((Bst.ev_grid P 𝒟).and (eventually_ge_atTop L_bv)).and ((hgb1.and hgb2).and (eventually_ge_atTop L_u))).and
      (((eventually_ge_atTop L_loc).and (hany.and hdisj)).and ((hgn.and (Asm.grid_add Em 𝒟 hIn hω hm K')).and ((eventually_ge_atTop L_tb).and ((Asm.tgt_ok 𝒟).and hsh_ev)))))
  set C_fin : ℝ := C_gb1 + C_gb2 + 2 * C_gn * C_u + 2 * C_gn * |C_loc| + 2 * C_any * (|C_loc| + 1) + C_dis
  refine ⟨C_fin, L₀, fun L hL I Ψ ξ B v Y' q τ j hΨ hf hξ hfξ hτ hB hY' hv hnear hconst => ?_⟩
  obtain ⟨⟨⟨hev, hLbv⟩, ⟨hgb1, hgb2⟩, hLu⟩, ⟨hLloc, hany, hdisj⟩, ⟨hgn, hadd⟩, hLtb, htgt, hsh⟩ := hall L hL
  obtain ⟨hL1, hlog, hneg, hB_qtr, hexp2, _⟩ := hev
  have hL0 : 0 < L := by linarith
  have hY0 : 0 < P.Y := Steps.Y_pos P
  have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
  have hpow3 : L ^ (-((3 : ℕ) : ℝ)) = L ^ (-3 : ℝ) := by norm_num
  have hp32 := Bst.pow_three_two hL1
  -- upgrade energy `Y'` to `Y₀ = max Y' 0` and symbols to `K'`
  set Y₀ := max Y' 0
  have hY₀0 : 0 ≤ Y₀ := le_max_right _ _
  have hYP : Y₀ ≤ P.Y := max_le hY' hY0.le
  have hv₀ : IsState Em c L Y₀ q B v := Spc.isState_mono Em hv le_rfl hL0.le (le_max_left _ _) le_rfl fun _ => subset_rfl
  have hΨ' : IsSym P K' L 1 Ψ := Bst.isSym_mono hΨ hKK'
  have hf' : Flat P K' L 1 Ψ := Bst.flat_mono zero_le_one hf hKK'
  have hnear' : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ K' 0 * L := fun w z n o t l hr hne i =>
    (hnear w z n o t l hr hne i).trans (mul_le_mul_of_nonneg_right (hKK' 0) hL0.le)
  set Θ₁ := Sym.diag ξ
  set Θ₂ := Sym.diag fun w n o l => 1 - ξ w n o l
  have hΘ₁' : IsSym P K' L 1 Θ₁ := Bst.isSym_mono hξ hKK'
  have hξ_abs : IsSym P (fun N => |K N|) L 1 Θ₁ := Bst.isSym_mono hξ fun N => le_abs_self _
  have hfξ_abs : Flat P (fun N => |K N|) L 1 Θ₁ := Bst.flat_mono zero_le_one hfξ fun N => le_abs_self _
  obtain ⟨hΘ₂', hfΘ₂'⟩ := Bst.one_sub_sym hL1 hξ_abs hfξ_abs
  -- regions
  set B' := Reg.nbhd (L ^ (1 / 4 : ℝ)) B
  set B₀ := Bst.ballReg P L I
  set B₀' := Reg.nbhd (L ^ (1 / 4 : ℝ)) B₀
  set V := T.boostStep I j L τ
  set D₀ : T.Fam I →L[ℂ] T.Fam I := (opGrid Em 𝒟 L B₀' Ψ).comp V - V.comp (opGrid Em 𝒟 L B₀ Ψ)
  have hreach0 : 0 ≤ 𝒟.reach * L := mul_nonneg (Asm.reach_pos 𝒟).le hL0.le
  have h40 : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
  have hδ0 : 0 ≤ L ^ (1 + 2 * P.δ) := by positivity
  have hB_sub4 : ∀ w, B w ⊆ {x | dist x.2 0 ≤ L ^ (1 + 2 * P.δ) / 4} := fun w x hx =>
    show dist x.2 0 ≤ L ^ (1 + 2 * P.δ) / 4 from le_trans (hB w hx) (by linarith)
  have hB'_sub4 : ∀ w, B' w ⊆ {x | dist x.2 0 ≤ L ^ (1 + 2 * P.δ) / 4} := fun w x hx =>
    show dist x.2 0 ≤ L ^ (1 + 2 * P.δ) / 4 from le_trans (Bst.nbhd_ball_sub hB w hx) (by linarith)
  have hBB₀ : ∀ w, B w ⊆ B₀ w := fun w x hx =>
    show dist x.2 0 ≤ L ^ (1 + 2 * P.δ) from le_trans (hB_sub4 w hx) (by linarith)
  have hB'B₀' : ∀ w, B' w ⊆ B₀' w := fun w x ⟨y, hy, hxy⟩ => ⟨y, hBB₀ w hy, hxy⟩
  have hB₀_exp : ∀ w, B₀ w ⊆ {x | dist x.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := fun w x hx =>
    le_trans hx (le_trans (le_add_of_nonneg_right (by positivity)) hexp2)
  have hB₀'_exp : ∀ w, B₀' w ⊆ {x | dist x.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := fun w x hx => by
    have h1 : dist x.2 0 ≤ L ^ (1 / 4 : ℝ) + L ^ (1 + 2 * P.δ) := Bst.nbhd_ball_sub (fun _ => subset_rfl) w hx
    exact h1.trans ((by linarith : L ^ (1 / 4 : ℝ) + L ^ (1 + 2 * P.δ) ≤ L ^ (1 + 2 * P.δ) + 4 * L ^ (1 / 4 : ℝ)).trans hexp2)
  have hB_exp : ∀ w, B w ⊆ {x | dist x.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := fun w => (hBB₀ w).trans (hB₀_exp w)
  have hB_cell : IsCell L B := fun w => ⟨fun _ => 0, hB_exp w⟩
  have hB_balls : ∀ w, Asm.InBalls (Asm.Rb L) (B w) := hB_cell.balls hL0.le
  have hB₀_balls : ∀ w, Asm.InBalls (Asm.Rb L) (B₀ w) := (show IsCell L B₀ from fun w => ⟨fun _ => 0, hB₀_exp w⟩).balls hL0.le
  have hB₀'_balls : ∀ w, Asm.InBalls (Asm.Rb L) (B₀' w) := (show IsCell L B₀' from fun w => ⟨fun _ => 0, hB₀'_exp w⟩).balls hL0.le
  have hT₀ : Asm.TgtOK 𝒟 L L B₀ Ψ := htgt L le_rfl I I B₀ Ψ hΨ'.occupied ((htb L hLtb I I B₀ Ψ hB₀_exp).two le_rfl hL1)
  have hT₀' : Asm.TgtOK 𝒟 L L B₀' Ψ := htgt L le_rfl I I B₀' Ψ hΨ'.occupied ((htb L hLtb I I B₀' Ψ hB₀'_exp).two le_rfl hL1)
  have hTB₁ : Asm.TgtOK 𝒟 L L B Θ₁ := htgt L le_rfl I I B Θ₁ hΘ₁'.occupied ((htb L hLtb I I B Θ₁ hB_exp).two le_rfl hL1)
  have hTB₂ : Asm.TgtOK 𝒟 L L B Θ₂ := htgt L le_rfl I I B Θ₂ hΘ₂'.occupied ((htb L hLtb I I B Θ₂ hB_exp).two le_rfl hL1)
  have nD₀ : ∀ x, ‖D₀ x‖ ≤ 2 * C_gn * L ^ (1 / 50 : ℝ) * ‖x‖ := fun x => by
    change ‖opGrid Em 𝒟 L B₀' Ψ (V x) - V (opGrid Em 𝒟 L B₀ Ψ x)‖ ≤ _
    have g1 : ‖opGrid Em 𝒟 L B₀' Ψ (V x)‖ ≤ C_gn * L ^ (1 / 50 : ℝ) * ‖x‖ := by
      have := hgn I I B₀' Ψ 1 hΨ' hB₀'_balls hT₀' (V x)
      rw [mul_one, Spc.boostStep_norm I j hL0] at this; exact this
    have g2 : ‖V (opGrid Em 𝒟 L B₀ Ψ x)‖ ≤ C_gn * L ^ (1 / 50 : ℝ) * ‖x‖ := by
      rw [Spc.boostStep_norm I j hL0]
      have := hgn I I B₀ Ψ 1 hΨ' hB₀_balls hT₀ x
      rwa [mul_one] at this
    exact (norm_sub_le _ _).trans ((add_le_add g1 g2).trans_eq (by ring))
  -- Step 1: switch `(B, B')` to `(B₀, B₀')` on `v`
  have step1_a : ‖V (opGrid Em 𝒟 L B Ψ v) - V (opGrid Em 𝒟 L B₀ Ψ v)‖ ≤ C_gb1 * (q * L ^ (-2 : ℝ)) := by
    rw [← map_sub, Spc.boostStep_norm I j hL0]
    exact hgb1 I B B₀ Ψ q Y₀ v hΨ' hB_sub4 hBB₀ hB₀_exp (by linarith) hv₀
  have hVv : IsState Em c_bv L ((1 + L ^ (-(1 / 2) : ℝ)) * Y₀) q B' (V v) :=
    hbst L hLbv I B v Y₀ q τ j hBB₀ (by linarith) hτ hv₀
  have hEV : (1 + L ^ (-(1 / 2) : ℝ)) * Y₀ ≤ 1003 / 1000 * P.Y :=
    (mul_le_mul_of_nonneg_left hYP (by positivity)).trans ((mul_le_mul_of_nonneg_right (by linarith : 1 + L ^ (-(1 / 2) : ℝ) ≤ 1001 / 1000) hY0.le).trans (by linarith))
  have step1_b : ‖opGrid Em 𝒟 L B' Ψ (V v) - opGrid Em 𝒟 L B₀' Ψ (V v)‖ ≤ C_gb2 * (q * L ^ (-2 : ℝ)) :=
    hgb2 I B' B₀' Ψ q _ (V v) hΨ' hB'_sub4 hB'B₀' hB₀'_exp hEV hVv
  -- Step 2: split `v` into `z₁ + z₂` plus negligible error
  set z₁ := opGrid Em 𝒟 L B Θ₁ v
  set z₂ := opGrid Em 𝒟 L B Θ₂ v
  have hsum_sym : (fun w z n o t l => Θ₁ w z n o t l + Θ₂ w z n o t l) = Spc.oneSym I := by
    funext w z n o t l
    change Sym.diag ξ w z n o t l + (Sym.diag fun w n o l => 1 - ξ w n o l) w z n o t l = Spc.oneSym I w z n o t l
    rw [Bst.diag_one_sub]
    dsimp only
    ring
  have hz_add : z₁ + z₂ = opGrid Em 𝒟 L B (Spc.oneSym I) v := by
    have := congrArg (fun A : T.Fam I →L[ℂ] T.Fam I => A v) (hadd I I B Θ₁ Θ₂ 1 1 hΘ₁' hΘ₂' hB_balls hTB₁ hTB₂)
    rw [hsum_sym, add_apply] at this
    exact this.symm
  have hz_unit : ‖v - (z₁ + z₂)‖ ≤ C_u * (q * L ^ (-3 : ℝ)) := by
    rw [hz_add, norm_sub_rev]
    have h1 := hun L hLu I B v Y₀ q hB_cell hYP hv₀
    rw [hpow3] at h1
    exact h1.trans_eq (by ring)
  have step2 : ‖D₀ (v - (z₁ + z₂))‖ ≤ 2 * C_gn * C_u * (q * L ^ (-2 : ℝ)) := by
    refine (nD₀ _).trans ?_
    calc 2 * C_gn * L ^ (1 / 50 : ℝ) * ‖v - (z₁ + z₂)‖
        ≤ 2 * C_gn * L ^ (1 / 50 : ℝ) * (C_u * (q * L ^ (-3 : ℝ))) := mul_le_mul_of_nonneg_left hz_unit (by positivity)
      _ = 2 * C_gn * C_u * q * (L ^ (1 / 50 : ℝ) * L ^ (-3 : ℝ)) := by ring
      _ ≤ 2 * C_gn * C_u * q * L ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hp32 (by positivity)
      _ = _ := by ring
  -- Step 3: localize `z₁`, shrink its state size to `‖z₁‖ + O(q L^{-3})`, and apply `ball_comm_any`
  set B₁ := Reg.nbhd (𝒟.reach * L) B
  have hB₁_sub : ∀ w, B₁ w ⊆ {x | dist x.2 0 ≤ 𝒟.reach * L + 2 * L ^ (1 + P.δ)} := Bst.nbhd_ball_sub hB
  have hB₁_cell : IsCell L B₁ := fun w => ⟨fun _ => 0, fun x hx =>
    show dist x.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) from
      le_trans (hB₁_sub w hx) (le_trans (by linarith : 𝒟.reach * L + 2 * L ^ (1 + P.δ) ≤ L ^ (1 + 2 * P.δ) / 4)
        (by linarith))⟩
  obtain ⟨s₁, hs₁, hzs₁⟩ := hloc L hLloc I I Θ₁ 1 B B₁ v Y₀ q hΘ₁' hB_cell hB₁_cell hYP hv₀ fun w z n o t l _ hne hin => by
    classical
    by_cases hw : w = z
    · subst hw
      change Sym.diag ξ w w n o t l ≠ 0 at hne
      rw [Spc.diag_self] at hne
      by_cases ho : o = t ∧ Function.Surjective o
      · rw [← ho.1]; exact hin
      · rw [ite_eq_right ho] at hne; exact absurd rfl hne
    · exact absurd (Spc.diag_ne ξ hw n o t l) hne
  rw [hpow3, mul_one] at hzs₁
  have hzs₁_abs : ‖z₁ - s₁‖ ≤ |C_loc| * q * L ^ (-3 : ℝ) :=
    hzs₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C_loc) hq) (by positivity))
  have step3_err : ‖D₀ (z₁ - s₁)‖ ≤ 2 * C_gn * |C_loc| * (q * L ^ (-2 : ℝ)) := by
    refine (nD₀ _).trans ?_
    calc 2 * C_gn * L ^ (1 / 50 : ℝ) * ‖z₁ - s₁‖
        ≤ 2 * C_gn * L ^ (1 / 50 : ℝ) * (|C_loc| * q * L ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_left hzs₁_abs (by positivity)
      _ = 2 * C_gn * |C_loc| * q * (L ^ (1 / 50 : ℝ) * L ^ (-3 : ℝ)) := by ring
      _ ≤ 2 * C_gn * |C_loc| * q * L ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hp32 (by positivity)
      _ = _ := by ring
  set q₁ := ‖z₁‖ + (|C_loc| + 1) * q * L ^ (-3 : ℝ)
  have hq30 : 0 ≤ q * L ^ (-3 : ℝ) := by positivity
  have hloc_le : |C_loc| * q * L ^ (-3 : ℝ) ≤ (|C_loc| + 1) * q * L ^ (-3 : ℝ) := by
    have : (|C_loc| + 1) * q * L ^ (-3 : ℝ) = |C_loc| * q * L ^ (-3 : ℝ) + q * L ^ (-3 : ℝ) := by ring
    linarith
  have hs₁_abs : IsState Em c_loc L ((1 + 1 / Real.log L) * Y₀) (|C_loc| * q) (Reg.nbhd (𝒟.reach * L) B₁) s₁ :=
    Spc.isState_mono Em hs₁ le_rfl hL0.le le_rfl (by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hq) fun _ => subset_rfl
  have hs₁_norm : ‖s₁‖ ≤ q₁ := by
    have e_s : s₁ = z₁ - (z₁ - s₁) := by abel
    rw [e_s]
    calc ‖z₁ - (z₁ - s₁)‖ ≤ ‖z₁‖ + |C_loc| * q * L ^ (-3 : ℝ) := (norm_sub_le _ _).trans (add_le_add le_rfl hzs₁_abs)
      _ ≤ q₁ := by simp only [q₁]; linarith
  have hs₁_sh : IsState Em (c_loc / 2) L ((1 + 1 / Real.log L) * Y₀) q₁ (Reg.nbhd (𝒟.reach * L) B₁) s₁ :=
    Spc.state_shrink Em hs₁_abs hs₁_norm (by
      calc |C_loc| * q * Real.exp (-(c_loc / 2 * L ^ (1 / 20 : ℝ)))
          ≤ |C_loc| * q * L ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left hsh (by positivity)
        _ ≤ q₁ := by simp only [q₁]; linarith [norm_nonneg z₁])
  have hB₂_sub4 : ∀ w, Reg.nbhd (𝒟.reach * L) B₁ w ⊆ {x | dist x.2 0 ≤ L ^ (1 + 2 * P.δ) / 4} := fun w x hx =>
    show dist x.2 0 ≤ L ^ (1 + 2 * P.δ) / 4 from le_trans (Bst.nbhd_ball_sub hB₁_sub w hx) (by linarith)
  have hd_log : 1 / Real.log L ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hY₁ : (1 + 1 / Real.log L) * Y₀ ≤ 1001 / 1000 * P.Y :=
    (mul_le_mul_of_nonneg_left hYP (by positivity)).trans ((mul_le_mul_of_nonneg_right (by linarith : 1 + 1 / Real.log L ≤ 1001 / 1000) hY0.le).trans (by linarith))
  have step3_main : ‖D₀ s₁‖ ≤ 2 * C_any / L * ‖z₁‖ + 2 * C_any * (|C_loc| + 1) * (q * L ^ (-2 : ℝ)) := by
    have h1 := hany I (Reg.nbhd (𝒟.reach * L) B₁) Ψ q₁ _ τ j s₁ hΨ' hf' hnear' hτ hB₂_sub4 hY₁ hs₁_sh
    have hq₁0 : 0 ≤ q₁ := (norm_nonneg _).trans hs₁_norm
    have h2 : L⁻¹ * q₁ + q₁ * L ^ (-2 : ℝ) ≤ 2 * L⁻¹ * q₁ := by
      have : q₁ * L ^ (-2 : ℝ) ≤ L⁻¹ * q₁ := by rw [mul_comm q₁]; exact mul_le_mul_of_nonneg_right (Bst.pow_two_inv hL1) hq₁0
      linarith
    have h3 : L⁻¹ * ((|C_loc| + 1) * q * L ^ (-3 : ℝ)) ≤ (|C_loc| + 1) * (q * L ^ (-2 : ℝ)) := by
      calc L⁻¹ * ((|C_loc| + 1) * q * L ^ (-3 : ℝ)) = (|C_loc| + 1) * q * (L⁻¹ * L ^ (-3 : ℝ)) := by ring
        _ ≤ (|C_loc| + 1) * q * L ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left (Bst.pow_inv_three_two hL1) (by positivity)
        _ = _ := by ring
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hC_any).trans ?_)
    calc C_any * (2 * L⁻¹ * q₁) = 2 * C_any / L * ‖z₁‖ + 2 * C_any * (L⁻¹ * ((|C_loc| + 1) * q * L ^ (-3 : ℝ))) := by
          simp only [q₁, div_eq_mul_inv]; ring
      _ ≤ 2 * C_any / L * ‖z₁‖ + 2 * C_any * ((|C_loc| + 1) * (q * L ^ (-2 : ℝ))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = _ := by ring
  -- Step 4: bound `D₀ z₂` via `ball_comm_disj`
  have step4 : ‖D₀ z₂‖ ≤ C_dis * (q * L ^ (-2 : ℝ)) :=
    hdisj I B Ψ ξ q Y₀ τ j v hΨ' hf' hnear' hΘ₂' hfΘ₂' hconst hτ hB hY₀0 hYP hv₀
  -- Step 5: assemble everything
  have e_all : opGrid Em 𝒟 L B' Ψ (V v) - V (opGrid Em 𝒟 L B Ψ v) =
      (opGrid Em 𝒟 L B' Ψ (V v) - opGrid Em 𝒟 L B₀' Ψ (V v)) -
      (V (opGrid Em 𝒟 L B Ψ v) - V (opGrid Em 𝒟 L B₀ Ψ v)) +
      D₀ (v - (z₁ + z₂)) + D₀ (z₁ - s₁) + D₀ s₁ + D₀ z₂ := by
    have eD : D₀ v = D₀ (v - (z₁ + z₂)) + D₀ (z₁ - s₁) + D₀ s₁ + D₀ z₂ := by
      simp only [map_sub, map_add]; abel
    have eD0 : opGrid Em 𝒟 L B' Ψ (V v) - V (opGrid Em 𝒟 L B Ψ v) =
        (opGrid Em 𝒟 L B' Ψ (V v) - opGrid Em 𝒟 L B₀' Ψ (V v)) -
        (V (opGrid Em 𝒟 L B Ψ v) - V (opGrid Em 𝒟 L B₀ Ψ v)) + D₀ v := by
      change _ = _ + (opGrid Em 𝒟 L B₀' Ψ (V v) - V (opGrid Em 𝒟 L B₀ Ψ v))
      abel
    rw [eD0, eD]
    abel
  rw [e_all]
  have h2C_le : 2 * C_any ≤ C_fin := by
    simp only [C_fin]
    have : 0 ≤ C_gb1 + C_gb2 + 2 * C_gn * C_u + 2 * C_gn * |C_loc| + C_dis := by positivity
    have : 0 ≤ 2 * C_any * |C_loc| := by positivity
    linarith
  have h2C_z₁ : 2 * C_any / L * ‖z₁‖ ≤ C_fin / L * ‖z₁‖ := by
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2C_le (inv_nonneg.2 hL0.le)) (norm_nonneg _)
  have hpow_32 : q * L ^ (-2 : ℝ) ≤ q * L ^ (-(3 / 2) : ℝ) :=
    mul_le_mul_of_nonneg_left (Bst.pow_two_32 hL1) hq
  have hCfin0 : 0 ≤ C_fin := by positivity
  calc _ ≤ ((C_gb2 * (q * L ^ (-2 : ℝ)) + C_gb1 * (q * L ^ (-2 : ℝ))) + 2 * C_gn * C_u * (q * L ^ (-2 : ℝ)) +
          2 * C_gn * |C_loc| * (q * L ^ (-2 : ℝ)) + (2 * C_any / L * ‖z₁‖ + 2 * C_any * (|C_loc| + 1) * (q * L ^ (-2 : ℝ)))) +
          C_dis * (q * L ^ (-2 : ℝ)) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add step1_b step1_a)) step2)) step3_err)) step3_main)) step4)
    _ = 2 * C_any / L * ‖z₁‖ + C_fin * (q * L ^ (-2 : ℝ)) := by simp only [C_fin]; ring
    _ ≤ C_fin / L * ‖z₁‖ + C_fin * (q * L ^ (-(3 / 2) : ℝ)) :=
        add_le_add h2C_z₁ (mul_le_mul_of_nonneg_left hpow_32 hCfin0)
    _ = C_fin / L * ‖z₁‖ + C_fin * q * L ^ (-(3 / 2) : ℝ) := by ring

end

end IsingCompleteness
