-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialPointEnd

/-!
# One cluster in every factor, for the operators of the grids

The last step of the proof of `opGrid_one_point`: the operator of the grids is the operator of the cutting with one cell for every factor.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

lemma diag_pos {I : Idx} (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) {w : I.W} {n : ℕ} {o t : Fin n → I.ι w} (h : o = t ∧ Function.Surjective o) (l : Fin n → Pt) : Sym.diag f w w n o t l = f w n o l := by
  classical
  rw [diag_self]; exact if_pos h

lemma diag_neg {I : Idx} (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) {w : I.W} {n : ℕ} {o t : Fin n → I.ι w} (h : ¬(o = t ∧ Function.Surjective o)) (l : Fin n → Pt) : Sym.diag f w w n o t l = 0 := by
  classical
  rw [diag_self]; exact if_neg h

/-- Means of isometries. -/
lemma mean_sub {ι : Type} [Fintype ι] {h : (ι → Mv) → ℂ} (hh : Integrable h) (A : (ι → Mv) → T.HH ι →L[ℂ] T.HH ι) (hA : ∀ a x, ‖A a x‖ = ‖x‖) (hi : ∀ x, Integrable fun a => h a • A a x) (x x' : T.HH ι) :
    ‖(∫ a, h a • A a x) - ∫ a, h a • A a x'‖ ≤ (∫ a, ‖h a‖) * ‖x - x'‖ := by
  rw [← integral_sub (hi x) (hi x'), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hh.norm.mul_const _) (Eventually.of_forall fun a => ?_)
  rw [← smul_sub, ← map_sub, norm_smul, hA]

lemma fin_scale (K₀ n : ℝ) {ε₁ c₁ : ℝ} (hε : 0 < ε₁) (hc₁ : 0 < c₁) : ∃ L₀ : ℝ, ∀ L ≥ L₀, 1 ≤ L ∧ L ≤ Real.exp (L ^ (1 / 40 : ℝ)) ∧ L ^ (1 / 2 : ℝ) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) ∧ Real.exp (-(c₁ * L ^ (1 / 20 : ℝ))) ≤ L ^ (-(1 / 2) : ℝ) ∧
    L ^ (-(1 : ℝ)) ≤ L ^ (-(1 / 2) : ℝ) ∧ K₀ * L ^ (1 / 2 : ℝ) ≤ ε₁ * L ∧ L ^ (1 / 3 : ℝ) ≤ L ^ (1 / 2 : ℝ) ∧ L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 2 : ℝ) ∧ n ≤ Real.exp (L ^ (1 / 40 : ℝ)) := by
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 1, exp_large, log_small (1 / 2) (two_pos) (by norm_num : (0 : ℝ) < 1 / 100), asy_neg 0 (1 / 2) hc₁ (by norm_num : (0 : ℝ) < 1 / 20), rpow_small K₀ hε (by norm_num : (1 / 2 : ℝ) < 1), eventually_ge_atTop n] with L a1 a2 a3 a4 a5 a6
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_zero, one_mul] at a4
  rw [Real.rpow_one] at a5
  refine ⟨a1, a2, ?_, a4, Real.rpow_le_rpow_of_exponent_le a1 (by norm_num), a5, Real.rpow_le_rpow_of_exponent_le a1 (by norm_num), Real.rpow_le_rpow_of_exponent_le a1 (by norm_num), a6.trans a2⟩
  rw [Real.rpow_def_of_pos hL0]
  exact Real.exp_le_exp.2 (by linarith)

set_option maxHeartbeats 1600000 in
-- one long assembly
/-- **One cluster in every factor**, the second of the three properties. -/
theorem opGrid_one_point_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (h : 𝓢(ι → Vec3 × (ℝ × ℝ), ℂ)) (K : ℕ → ℝ), ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (f : ∀ n : ℕ, (Fin n → ι) → (Fin n → Pt) → ℂ) (z : ι → Plane)
    (v : T.Fam (Idx.single ι)) (Y' q : ℝ), IsSym P K L 1 (Sym.diag (I := Idx.single ι) fun _ => f) → (∀ i, dist (z i) 0 ≤ L ^ (1 + P.δ)) → Y' ≤ P.Y →
    IsState Em c L Y' q (I := Idx.single ι) (fun _ => balls z fun _ => L ^ (1 / 2 : ℝ)) v →
    (∀ (o : Fin (Fintype.card ι) ≃ ι) l, Room P.m P.Y (1 / 6) l → f _ o l = ∫ a, h a * Complex.exp (Complex.I * ((∑ i, ((l (o.symm i)).1 * (a i).1.2.2 - (l (o.symm i)).2.1 0 * (a i).1.1 - (l (o.symm i)).2.1 1 * (a i).1.2.1 +
      (l (o.symm i)).1 * ((l (o.symm i)).2.2 0 * (a i).2.1 + (l (o.symm i)).2.2 1 * (a i).2.2) / L) : ℝ) : ℂ))) →
      (let u : T.HH ι := opGrid Em 𝒟 L (fun _ => balls z fun _ => L ^ (1 / 2 : ℝ)) (Sym.diag (I := Idx.single ι) fun _ => f) v ()
        let x : T.HH ι := v ()
        ‖u - ∫ a, h a • T.smallMotion L a x‖) ≤ C * q * L ^ (-(1 / 2) : ℝ) := by
  obtain ⟨Cf, hCf, heq⟩ := opSum_eq Em hIn hω
  obtain ⟨C₁, hC₁, hone⟩ := opCut_one Em hIn hω hm
  refine ⟨max (Cf P) C₁, hC₁.trans (le_max_right _ _), fun 𝒟 h𝒟 ι _ _ h K c hc => ?_⟩
  have hε := 𝒟.ε₁_pos
  have h𝒟1 : Cf P * 𝒟.ε₁ ≤ 𝒟.κ := le_trans (by gcongr; exact le_max_left _ _) h𝒟
  have h𝒟2 : C₁ * 𝒟.ε₁ ≤ 𝒟.κ := le_trans (by gcongr; exact le_max_right _ _) h𝒟
  obtain ⟨c₀, hc₀, L₁, hf1, -⟩ := first_state Em 𝒟 hIn hω hm
  obtain ⟨c₁, hc₁, L₂, hf2'⟩ := first_state_room Em 𝒟 hIn hω hm c hc
  obtain ⟨Me, hMe, hends⟩ := ends_norm (T := T) 𝒟
  have hhi : Integrable h := h.integrable
  set H₀ := ∫ a, ‖h a‖ with hH₀
  have pH₀ : 0 ≤ H₀ := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨L₃, h3⟩ := fin_scale (cellK ι) (Fintype.card ι) hε hc₁
  have hYpos := P.m_pos.trans_le P.Y_large
  by_cases hι : Fintype.card ι ≤ P.n₀
  swap
  · -- too many factors
    refine ⟨H₀, max 0 (max L₁ (max L₂ L₃)), fun L hL f z v Y' q hΨ hz hY' hv hf => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hL
    obtain ⟨hL0, hL1, hL2, hL3⟩ := hL
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h3 L hL3
    have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
    have hcell : IsCell (I := Idx.single ι) L fun _ => balls z fun _ => L ^ (1 / 2 : ℝ) := fun _ => ⟨z, fun x hx => le_trans (show dist x.2 (z x.1) ≤ L ^ (1 / 2 : ℝ) from hx) a3⟩
    have h0 : famMap T (I := Idx.single ι) (fun _ => 𝒟.first Em (balls z fun _ => L ^ (1 / 2 : ℝ))) v = 0 := by
      have e0 : ‖𝒟.first Em (balls z fun _ => L ^ (1 / 2 : ℝ))‖ ≤ 0 := by rw [(ends_eq_zero Em 𝒟 hm ι (not_le.1 hι)).2, norm_zero]
      have e1 := (famMap_spec (T := T) (I := Idx.single ι) (fun _ => 𝒟.first Em (balls z fun _ => L ^ (1 / 2 : ℝ))) le_rfl fun _ => e0).2
      exact norm_le_zero_iff.1 (((famMap T _).le_of_opNorm_le e1 v).trans (by rw [zero_mul]))
    have h1 := hf2' L hL2 (Idx.single ι) (fun _ => balls z fun _ => L ^ (1 / 2 : ℝ)) v q hcell (isState_mono Em hv le_rfl hL0 (by linarith) le_rfl fun _ => subset_rfl)
    have h2 : ‖v‖ ≤ q * L ^ (-(1 / 2) : ℝ) := by
      have h4 : ‖(0 : T.Fam (Idx.single ι)) - v‖ ≤ q * Real.exp (-(c₁ * L ^ (1 / 20 : ℝ))) := by rw [← h0]; exact h1
      rw [zero_sub, norm_neg] at h4
      exact h4.trans (mul_le_mul_of_nonneg_left a4 hq)
    have h4 : opGrid Em 𝒟 L (fun _ => balls z fun _ => L ^ (1 / 2 : ℝ)) (Sym.diag (I := Idx.single ι) fun _ => f) v = 0 := by
      change opSum Em 𝒟 L _ _ (famMap T (I := Idx.single ι) (fun _ => 𝒟.first Em (balls z fun _ => L ^ (1 / 2 : ℝ))) v) = 0
      rw [h0, map_zero]
    let x : T.HH ι := v ()
    have h5 : ‖x‖ ≤ q * L ^ (-(1 / 2) : ℝ) := (lp.norm_apply_le_norm (p := 2) (by norm_num) v ()).trans h2
    have h6 := mean_sub (T := T) hhi (fun a => T.smallMotion L a) (fun a x => smallMotion_norm L a x) (fun x => smallMotion_integrable L hhi x) 0 x
    have h7 : (∫ a, h a • T.smallMotion L a (0 : T.HH ι)) = 0 := by simp
    rw [h7, zero_sub, zero_sub, norm_neg, norm_neg] at h6
    let u₀ : T.HH ι := opGrid Em 𝒟 L (fun _ => balls z fun _ => L ^ (1 / 2 : ℝ)) (Sym.diag (I := Idx.single ι) fun _ => f) v ()
    have h8 : u₀ = 0 := congrArg (fun x : T.Fam (Idx.single ι) => (x () : T.HH ι)) h4
    change ‖u₀ - ∫ a, h a • T.smallMotion L a x‖ ≤ _
    rw [h8, zero_sub, norm_neg]
    refine h6.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h5 pH₀
  obtain ⟨Cc, L₄, hCc, hcore⟩ := one_core Em hIn hω hm 𝒟 ι hι h c₀ hc₀
  obtain ⟨C₅, L₅, h5⟩ := heq P P hm hm 𝒟 𝒟 h𝒟1 h𝒟1 K c₀ hc₀ 1
  obtain ⟨⟨C₆, L₆, h6⟩, -⟩ := hone 𝒟 h𝒟2 c₀ hc₀ 1
  obtain ⟨Ca, L₇, hap⟩ := opCut_apply Em 𝒟 hIn hω hm K
  obtain ⟨Cb, L₈, hap'⟩ := opCut_apply Em 𝒟 hIn hω hm fun _ => 1
  obtain ⟨L₉, h9⟩ := Tame.diag P 𝒟.reach (reach_pos 𝒟).le
  set k₄ := Me * Cc + |C₆| with hk₄
  have pk₄ : 0 ≤ k₄ := by positivity
  refine ⟨|C₅| + Me * Cc + H₀ * (2 * k₄) + Cc + H₀ * (k₄ + 1), max L₁ (max L₂ (max L₃ (max L₄ (max L₅ (max L₆ (max L₇ (max L₈ L₉))))))), fun L hL f z v Y' q hΨ hz hY' hv hf => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9⟩ := hL
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h3 L hL3
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
  set w := L ^ (-(1 / 2) : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hL0 _
  set r := L ^ (1 / 2 : ℝ) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow a1 (by norm_num)
  let B : Reg (Idx.single ι) := fun _ => balls z fun _ => r
  let Ψ : Sym (Idx.single ι) (Idx.single ι) := Sym.diag (I := Idx.single ι) fun _ => f
  have hcell : IsCell (I := Idx.single ι) L B := fun _ => ⟨z, fun x hx => le_trans (show dist x.2 (z x.1) ≤ r from hx) a3⟩
  -- the first step
  let vF : T.Fam (Idx.single ι) := famMap T (I := Idx.single ι) (fun w => 𝒟.first Em (B w)) v
  have hst : IsState Em c₀ L (81 / 80 * P.Y) q (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) vF := isState_mono Em (hf1 L hL1 (Idx.single ι) B v hcell) le_rfl hL0.le le_rfl hv.norm fun _ => subset_rfl
  have hvF : ‖vF - v‖ ≤ q * w := (hf2' L hL2 (Idx.single ι) B v q hcell (isState_mono Em hv le_rfl hL0.le (by linarith) le_rfl fun _ => subset_rfl)).trans (mul_le_mul_of_nonneg_left a4 hq)
  let v₁ : T.HH ι := vF ()
  have hv₁n : ‖v₁‖ ≤ q := (lp.norm_apply_le_norm (p := 2) (by norm_num) vF ()).trans hst.norm
  have hv₁o : T.Occupied v₁ := hst.occupied ()
  have hnb : ∀ x ∈ nbhd (L ^ (1 / 4 : ℝ)) (balls z fun _ => r), dist x.2 (z x.1) ≤ r + L ^ (1 / 4 : ℝ) := fun x hx => LimB.nbhd_balls z _ _ hx
  have hv₁l : ‖Em.emb ι v₁ - S.KE ω (balls z fun _ => 2 * r) (Em.emb ι v₁)‖ ≤ q * Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) :=
    (LimB.norm_sub_KE_mono S (fun x hx => le_trans (hnb x hx) (show r + L ^ (1 / 4 : ℝ) ≤ 2 * r by linarith)) _).trans (state_loc Em hst)
  -- the cutting
  obtain ⟨𝒯, c', hF, hD, hbase⟩ := exists_cells z (show 0 < r by linarith)
  have hcut : CutFine 𝒯 𝒟.ε₁ L L := Fits_mono hF a6 (by linarith)
  let 𝒩 : Lists 𝒯 (Idx.single ι) := fun _ => oneCell (ι := ι) c'
  have hs : Short L 𝒩 := fun _ => le_trans (by exact_mod_cast card_oneCell_le (ι := ι) (c := c')) a9
  have hreg : ∀ ρ : ℝ, ρ ≤ r → ∀ w, Reg.nbhd (L ^ (1 / 4 : ℝ)) B w ⊆ cellReg 𝒯 𝒩 ρ w := fun ρ hρ w x hx => by
    refine ⟨c' x.1, mem_oneCell.2 rfl, fun y hy => hD x.1 y ?_⟩
    have := hnb x hx
    rw [dist_comm] at hy
    exact (dist_triangle y x.2 (z x.1)).trans (by linarith)
  have hQ0 : 0 ≤ q * w := by positivity
  have hq1 : ∀ {C : ℝ}, C * q * L ^ (-((1 : ℕ) : ℝ)) ≤ |C| * (q * w) := fun {C} => by
    rw [Nat.cast_one, mul_assoc]
    exact mul_le_mul (le_abs_self C) (mul_le_mul_of_nonneg_left a5 hq) (mul_nonneg hq (Real.rpow_nonneg hL0.le _)) (abs_nonneg _)
  -- the two operators
  have t4 : ‖opSum Em 𝒟 L B Ψ vF - opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ vF‖ ≤ |C₅| * (q * w) := by
    have h10 := h5 L hL5 𝒯 (Idx.single ι) (Idx.single ι) B 𝒩 𝒩 Ψ 1 q vF hcut hs hs hΨ hΨ hcell (h9 L hL9 (Idx.single ι) B _ hcell) (reach_diag 𝒟 𝒯 L 𝒩 _)
      (isState_mono Em hst le_rfl hL0.le (by rw [min_self]) le_rfl fun w x ⟨y, hy, hxy⟩ => ⟨y, hy, hxy.trans (by have := Real.rpow_nonneg hL0.le (1 / 4 : ℝ); linarith)⟩)
      (isState_mono Em hst le_rfl hL0.le (by rw [min_self]) le_rfl (hreg _ (by have := Real.rpow_nonneg hL0.le (1 / 3 : ℝ); linarith)))
    rw [mul_one] at h10
    exact h10.trans hq1
  have t1 : ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩 (oneSym (Idx.single ι)) vF - vF‖ ≤ |C₆| * (q * w) :=
    (h6 L hL6 𝒯 (Idx.single ι) 𝒩 q vF hcut hs (isState_mono Em hst le_rfl hL0.le (by linarith) le_rfl (hreg _ (by have := Real.rpow_nonneg hL0.le (1 / 3 : ℝ); linarith)))).trans hq1
  let y : T.HH ι := T.ecut 𝒟.φ ι v₁
  have hy1 : 𝒟.ends T ι v₁ = y := by change T.ecut 𝒟.φ ι (T.occ v₁) = _; rw [hv₁o]
  have hyo : T.occ y = y := by change T.occ (T.ecut 𝒟.φ ι v₁) = _; rw [← ecut_occ, hv₁o]
  have hy2 : 𝒟.ends T ι y = T.ecut 𝒟.φ ι y := by change T.ecut 𝒟.φ ι (T.occ y) = _; rw [hyo]
  let Ψ₀ : ∀ n : ℕ, (Fin n → ι) → (Fin n → ι) → (Fin n → Pt) → ℂ := fun n o t l => Ψ () () n o t l
  let Φ₀ : ∀ n : ℕ, (Fin n → ι) → (Fin n → ι) → (Fin n → Pt) → ℂ := fun n o t l => oneSym (Idx.single ι) () () n o t l
  have f1 : (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ vF () : T.HH ι) = 𝒟.ends T ι (entry Em 𝒟 𝒯 L (oneCell c') (oneCell c') Ψ₀ y) := by
    rw [← hy1]; exact opCut_single Em (hap L hL7 L 𝒯 _ _ 𝒩 𝒩 Ψ 1 le_rfl a2 hcut hs hs hΨ).2 vF
  have f2 : (opCut Em 𝒟 𝒯 L 𝒩 𝒩 (oneSym (Idx.single ι)) vF () : T.HH ι) = 𝒟.ends T ι (entry Em 𝒟 𝒯 L (oneCell c') (oneCell c') Φ₀ y) := by
    rw [← hy1]; exact opCut_single Em (hap' L hL8 L 𝒯 _ _ 𝒩 𝒩 (oneSym (Idx.single ι)) 1 le_rfl a2 hcut hs hs (oneSym_isSym P a1)).2 vF
  obtain ⟨g1, g2, g3⟩ := hcore L hL4 𝒯 c' z q v₁ Ψ₀ Φ₀ hD hbase hz hq hv₁n hv₁o hv₁l (fun n o t l hn => diag_neg (I := Idx.single ι) (fun _ => f) (w := ()) hn l) (fun n o t l hn => oneSym_neg (I := Idx.single ι) (w := ()) hn l)
    (fun o l hl => (diag_pos (I := Idx.single ι) (fun _ => f) (w := ()) ⟨rfl, o.surjective⟩ l).trans (hf o l hl)) (fun o l ho => oneSym_pos (I := Idx.single ι) (w := ()) ⟨rfl, ho⟩ l)
  let E₁ : T.HH ι := entry Em 𝒟 𝒯 L (oneCell c') (oneCell c') Φ₀ y
  let E₂ : T.HH ι := entry Em 𝒟 𝒯 L (oneCell c') (oneCell c') Ψ₀ y
  let U : (ι → Mv) → T.HH ι →L[ℂ] T.HH ι := fun a => UN T fun i => shp (𝒯.z (c' i)) L (a i)
  have hUi : ∀ x, Integrable fun a => h a • U a x := fun x => hhi.smul_bdd ‖x‖ (UN_continuous (continuous_pi fun i => (shp_continuous _ L).comp (continuous_apply i)) x).aestronglyMeasurable (Eventually.of_forall fun a => (UN_norm _ x).le)
  let W' : T.HH ι := ∫ a, h a • U a y
  have g1 : ‖E₁ - y‖ ≤ Cc * (q * w) := g1
  have g2 : ‖E₂ - W'‖ ≤ Cc * (q * w) := g2
  have g3 : ‖(∫ a, h a • T.smallMotion L a y) - W'‖ ≤ Cc * (q * w) := g3
  have hMe0 : 0 ≤ Me := by linarith
  -- the cutoff does almost nothing
  have t2 : ‖𝒟.ends T ι y - v₁‖ ≤ k₄ * (q * w) := by
    have b1 : ‖𝒟.ends T ι E₁ - v₁‖ ≤ |C₆| * (q * w) := by
      have b2 : ((opCut Em 𝒟 𝒯 L 𝒩 𝒩 (oneSym (Idx.single ι)) vF - vF) () : T.HH ι) = 𝒟.ends T ι E₁ - v₁ := congrArg (fun x : T.HH ι => x - v₁) f2
      rw [← b2]; exact (lp.norm_apply_le_norm (p := 2) (by norm_num) _ ()).trans t1
    have b3 : ‖𝒟.ends T ι (E₁ - y)‖ ≤ Me * (Cc * (q * w)) := ((𝒟.ends T ι).le_of_opNorm_le (hends ι) _).trans (mul_le_mul_of_nonneg_left g1 hMe0)
    calc ‖𝒟.ends T ι y - v₁‖ = ‖(𝒟.ends T ι E₁ - v₁) - 𝒟.ends T ι (E₁ - y)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ |C₆| * (q * w) + Me * (Cc * (q * w)) := (norm_sub_le _ _).trans (add_le_add b1 b3)
      _ = _ := by rw [hk₄]; ring
  have t3 : ‖v₁ - y‖ ≤ k₄ * (q * w) := by
    have b1 := cut_twice (A := T.ecut 𝒟.φ ι) (ecut_pos 𝒟) v₁
    refine b1.trans ?_
    rw [norm_sub_rev]
    have b2 : T.ecut 𝒟.φ ι (T.ecut 𝒟.φ ι v₁) = 𝒟.ends T ι y := hy2.symm
    rw [b2]; exact t2
  have t5 : ‖𝒟.ends T ι E₂ - 𝒟.ends T ι W'‖ ≤ Me * (Cc * (q * w)) := by
    rw [← map_sub]; exact ((𝒟.ends T ι).le_of_opNorm_le (hends ι) _).trans (mul_le_mul_of_nonneg_left g2 hMe0)
  have t6 : ‖𝒟.ends T ι W' - W'‖ ≤ H₀ * (2 * k₄ * (q * w)) := by
    have b1 : 𝒟.ends T ι W' = ∫ a, h a • U a (𝒟.ends T ι y) := by
      refine (ContinuousLinearMap.integral_comp_comm (𝒟.ends T ι) (hUi y)).symm.trans (integral_congr_ae (Eventually.of_forall fun a => ?_))
      beta_reduce
      rw [map_smul]
      congr 1
      change T.ecut 𝒟.φ ι (T.occ (UN T _ y)) = UN T _ (T.ecut 𝒟.φ ι (T.occ y))
      rw [occ_UN, ecut_UN]
    rw [b1]
    refine (mean_sub hhi U (fun a x => UN_norm _ x) hUi _ _).trans (mul_le_mul_of_nonneg_left ?_ pH₀)
    calc ‖𝒟.ends T ι y - y‖ = ‖(𝒟.ends T ι y - v₁) + (v₁ - y)‖ := by congr 1; abel
      _ ≤ k₄ * (q * w) + k₄ * (q * w) := (norm_add_le _ _).trans (add_le_add t2 t3)
      _ = _ := by ring
  let x : T.HH ι := v ()
  have t8 : ‖(∫ a, h a • T.smallMotion L a y) - ∫ a, h a • T.smallMotion L a x‖ ≤ H₀ * ((k₄ + 1) * (q * w)) := by
    refine (mean_sub hhi (fun a => T.smallMotion L a) (fun a x => smallMotion_norm L a x) (fun x => smallMotion_integrable L hhi x) y x).trans (mul_le_mul_of_nonneg_left ?_ pH₀)
    have b1 : ‖v₁ - x‖ ≤ q * w := (lp.norm_apply_le_norm (p := 2) (by norm_num) (vF - v) ()).trans hvF
    calc ‖y - x‖ = ‖(v₁ - x) - (v₁ - y)‖ := by congr 1; abel
      _ ≤ q * w + k₄ * (q * w) := (norm_sub_le _ _).trans (add_le_add b1 t3)
      _ = _ := by ring
  let u : T.HH ι := opGrid Em 𝒟 L B Ψ v ()
  have t4' : ‖u - 𝒟.ends T ι E₂‖ ≤ |C₅| * (q * w) := by
    have b2 : ((opSum Em 𝒟 L B Ψ vF - opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ vF) () : T.HH ι) = u - 𝒟.ends T ι E₂ := congrArg (fun x : T.HH ι => u - x) f1
    rw [← b2]; exact (lp.norm_apply_le_norm (p := 2) (by norm_num) _ ()).trans t4
  change ‖u - ∫ a, h a • T.smallMotion L a x‖ ≤ _
  calc ‖u - ∫ a, h a • T.smallMotion L a x‖ = ‖(u - 𝒟.ends T ι E₂) + (𝒟.ends T ι E₂ - 𝒟.ends T ι W') + (𝒟.ends T ι W' - W') - ((∫ a, h a • T.smallMotion L a y) - W') +
        ((∫ a, h a • T.smallMotion L a y) - ∫ a, h a • T.smallMotion L a x)‖ := by congr 1; abel
    _ ≤ |C₅| * (q * w) + Me * (Cc * (q * w)) + H₀ * (2 * k₄ * (q * w)) + Cc * (q * w) + H₀ * ((k₄ + 1) * (q * w)) :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t4' t5)) t6)) g3)) t8)
    _ = _ := by ring

end

end IsingCompleteness.Spc
