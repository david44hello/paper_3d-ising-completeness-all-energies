-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsCompImage

/-!
# One cutting: products
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

set_option maxHeartbeats 6400000 in
/-- **Products** for one cutting. -/
theorem opCut_comp (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J J' : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯 J) (𝒩'' : Lists 𝒯 J')
    (Ψ : Sym I J) (Φ : Sym J J') (A A' q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩' → Short L 𝒩'' → IsSym P K L A Ψ → IsSym P K L A' Φ → Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ →
      IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 6)) v →
        ‖opCut Em 𝒟 𝒯 L 𝒩' 𝒩'' Φ (opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v) - opCut Em 𝒟 𝒯 L 𝒩 𝒩'' (Φ.comp Ψ) v‖ ≤ C * A * A' * q * L ^ (-(1 / 2) : ℝ) ∧
        (Sym.Disjoint P Φ Ψ → ‖opCut Em 𝒟 𝒯 L 𝒩' 𝒩'' Φ (opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v)‖ ≤ C * A * A' * q * L ^ (-(N : ℝ))) := by
  classical
  obtain ⟨C₁, hC₁, hsq⟩ := StepsComp.blk_square Em hIn hω hm
  refine ⟨C₁, hC₁, fun 𝒟 h𝒟 K c hc N => ?_⟩
  have hY0 := Steps.Y_pos P
  have hm0 := P.m_pos
  obtain ⟨K', hK'⟩ := Steps.exists_isBlk 𝒟 K P.n₀
  obtain ⟨Cb, hCb⟩ := blk_apply (T := T) (P := P) K' P.n₀
  obtain ⟨c₂, hc₂, hst⟩ := blk_state Em hIn hω hm K' P.n₀ (c / 2) (half_pos hc)
  obtain ⟨Cs, Ls, hst⟩ := hst (N + 2)
  obtain ⟨Ce, Le, hCe, hends⟩ := StepsComp.blk_ends Em 𝒟 hIn hω hm K' (c / 2) (half_pos hc) (N + 2)
  obtain ⟨Ca, hCa, hana⟩ := StepsComp.ana_syn Em 𝒟 hIn hω hm c₂ hc₂
  obtain ⟨Cm, Lm, hmul⟩ := blk_mul Em hIn hω hm K' P.n₀ (c / 2) (half_pos hc)
  obtain ⟨Cd, Ld, hdis⟩ := blk_disjoint Em hIn hω hm K' P.n₀ (c / 2) (half_pos hc) N
  obtain ⟨Cq, Lq, hsq⟩ := hsq 𝒟 h𝒟 K (c / 2) (half_pos hc) (N + 2)
  obtain ⟨Lf, hLf, hfr⟩ := Steps.exists_frame_one Em hIn hω P.n₀ 𝒟.ε₁
  set D : ℝ := Real.sqrt (2 * P.n₀.factorial) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  set n₁ : ℝ := (P.n₀ : ℝ) + 1 with hn₁
  have hn0 : 0 < n₁ := by positivity
  set Ch : ℝ := Ca * ((|Cs| + Ce) * D + |Cs| * D) with hCh
  have hCh0 : 0 ≤ Ch := by positivity
  set C : ℝ := n₁ * (2 * (|Cb| * Ch)) + n₁ * (2 * ((|Cm| + |Cq|) * D)) + n₁ * (2 * (|Cd| * D)) with hC
  obtain ⟨La, hLa⟩ := eventually_atTop.1 (((StepsComp.ana_stateS Em 𝒟 hIn hω hm c hc).and hana).and ((StepsComp.names_bdd (S := S) (ω := ω) hIn hω P.n₀ 𝒟.ε₁).and
    ((StepsComp.ev_flat (41 / 40 * P.Y) (by positivity)).and ((StepsComp.ev_neglC (c₂ / 2) (half_pos hc₂) (N + 2)).and (Steps.ev_dom 100 (1 / 3) (1 / 4) (by norm_num) (by norm_num))))))
  refine ⟨C, max (max (max Ls Le) (max Lm Ld)) (max (max Lq Lf) (max La (Real.exp 1))), fun L hL 𝒯 I J J' 𝒩 𝒩' 𝒩'' Ψ Φ A A' q v hfit h𝒩 h𝒩' h𝒩'' hΨ hΦ hR hv => ?_⟩
  have hLs : Ls ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hLe : Le ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hLm : Lm ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
  have hLd : Ld ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
  have hLq : Lq ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  have hLf' : Lf ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  have hLa' : La ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hLexp : Real.exp 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  obtain ⟨⟨hanas, hana⟩, hbdd, ⟨hL1, hf1, -, -, hf4⟩, ⟨-, hnegl⟩, -, hdom⟩ := hLa L hLa'
  have hL0 : 0 < L := by linarith
  have hlog : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 hLexp
  have hA := hΨ.amp
  have hA' := hΦ.amp
  have hq := Steps.state_nonneg Em hv
  have hb := (hfr L hLf').2 𝒯 I 𝒩 hfit h𝒩
  have hb' := (hfr L hLf').2 𝒯 J 𝒩' hfit h𝒩'
  have hb'' := (hfr L hLf').2 𝒯 J' 𝒩'' hfit h𝒩''
  -- the margins
  have hstp : L ^ (1 / 4 : ℝ) = 16 * Steps.stp L := by unfold Steps.stp; ring
  have hs0 : 0 ≤ Steps.stp L := by unfold Steps.stp; positivity
  have hmar : 1600 * Steps.stp L ≤ L ^ (1 / 3 : ℝ) := by rw [hstp] at hdom; linarith
  set r := L ^ (1 / 3 : ℝ) / 6 with hr
  have hv' : IsState Em c L (41 / 40 * P.Y) q (fun w => Steps.inner 𝒯 (𝒩 w) r Set.univ) v := StepsComp.stateC_mono Em hv hL0.le le_rfl le_rfl le_rfl fun w x hx => ⟨hx, trivial⟩
  set X₁ : Set Plane := Metric.cthickening (3 * Steps.stp L) Set.univ with hX₁
  set X₂ : Set Plane := Metric.cthickening (4 * Steps.stp L + 3 * Steps.stp L) Set.univ with hX₂
  -- the energies
  set Y₁ := StepsComp.gainS L * (41 / 40 * P.Y) with hY₁
  have hYY : Y₁ ≤ 21 / 20 * P.Y := by
    have h1 := hf4.trans hf1
    calc Y₁ ≤ 42 / 41 * (41 / 40 * P.Y) := h1
      _ = _ := by ring
  have hε0L : 𝒟.ε₁ * L ≤ P.ε₀ * L := mul_le_mul_of_nonneg_right (StepsComp.eps_le 𝒟) hL0.le
  -- the parts, their images, and states near the images
  have hle : ∀ n : Fin (P.n₀ + 1), (n : ℕ) ≤ P.n₀ := fun n => Nat.lt_succ_iff.1 n.2
  let u : ∀ n : Fin (P.n₀ + 1), lp (fun _ : Steps.NIx 𝒯 𝒩 (n : ℕ) => T.HH (Fin n)) 2 := fun n => Steps.ana Em 𝒟 hm hb (hle n) v
  let F : ∀ n : ℕ, Steps.NIx 𝒯 𝒩 n → Steps.NIx 𝒯 𝒩' n → (Fin n → Pt) → ℂ := fun n => Steps.blkF 𝒟 L Ψ
  let G : ∀ n : ℕ, Steps.NIx 𝒯 𝒩' n → Steps.NIx 𝒯 𝒩'' n → (Fin n → Pt) → ℂ := fun n => Steps.blkF 𝒟 L Φ
  let y : ∀ n : Fin (P.n₀ + 1), lp (fun _ : Steps.NIx 𝒯 𝒩' (n : ℕ) => T.HH (Fin n)) 2 := fun n => blkOp T (fun x : Steps.NIx 𝒯 𝒩 (n : ℕ) => Steps.nbase x) L (F n) (u n)
  have hFb : ∀ n : Fin (P.n₀ + 1), IsBlk P K' L A (fun x : Steps.NIx 𝒯 𝒩 (n : ℕ) => Steps.nbase x) (fun x : Steps.NIx 𝒯 𝒩' (n : ℕ) => Steps.nbase x) (F n) := fun n => hK' L A 𝒯 I J 𝒩 𝒩' Ψ n hL1 (hle n) hΨ
  have hGb : ∀ n : Fin (P.n₀ + 1), IsBlk P K' L A' (fun x : Steps.NIx 𝒯 𝒩' (n : ℕ) => Steps.nbase x) (fun x : Steps.NIx 𝒯 𝒩'' (n : ℕ) => Steps.nbase x) (G n) := fun n => hK' L A' 𝒯 J J' 𝒩' 𝒩'' Φ n hL1 (hle n) hΦ
  have hus : ∀ n : Fin (P.n₀ + 1), IsState Em (c / 2) L Y₁ (D * q) (I := Idx.pts (Steps.NIx 𝒯 𝒩 (n : ℕ)) n) (fun x => Steps.pReg x.2 (r - 3 * Steps.stp L) X₁) (u n) := fun n =>
    hanas 𝒯 I 𝒩 hb n (hle n) r (41 / 40 * P.Y) q Set.univ v hfit h𝒩 (by rw [hr]; linarith) le_rfl hv'
  have hr1 : 0 ≤ r - 3 * Steps.stp L := by rw [hr]; linarith
  have husε : ∀ n : Fin (P.n₀ + 1), IsState Em (c / 2) L (21 / 20 * P.Y) (D * q) (I := Idx.pts (Steps.NIx 𝒯 𝒩 (n : ℕ)) n) (ptReg (fun x : Steps.NIx 𝒯 𝒩 (n : ℕ) => Steps.nbase x) (𝒟.ε₁ * L)) (u n) := fun n =>
    StepsComp.stateC_mono Em (hus n) hL0.le le_rfl hYY le_rfl fun w => StepsComp.regC_pt 𝒟 hr1 X₁ hfit le_rfl w
  have husε₀ : ∀ n : Fin (P.n₀ + 1), IsState Em (c / 2) L (21 / 20 * P.Y) (D * q) (I := Idx.pts (Steps.NIx 𝒯 𝒩 (n : ℕ)) n) (ptReg (fun x : Steps.NIx 𝒯 𝒩 (n : ℕ) => Steps.nbase x) (P.ε₀ * L)) (u n) := fun n =>
    StepsComp.stateC_mono Em (hus n) hL0.le le_rfl hYY le_rfl fun w => StepsComp.regC_pt 𝒟 hr1 X₁ hfit hε0L w
  set X := L ^ (-((N : ℝ) + 2)) with hX
  have hX0 : 0 < X := by positivity
  have hcast : (((N + 2 : ℕ) : ℝ)) = (N : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hnegl
  set Y₂ := (1 + 1 / (8 * Real.log L)) * Y₁ with hY₂
  set q₂ := |Cs| * A * (D * q) with hq₂
  have hex : ∀ n : Fin (P.n₀ + 1), ∃ y' : lp (fun _ : Steps.NIx 𝒯 𝒩' (n : ℕ) => T.HH (Fin n)) 2, IsState Em c₂ L Y₂ q₂ (I := Idx.pts (Steps.NIx 𝒯 𝒩' (n : ℕ)) n) (fun x => Steps.pReg x.2 (r - 3 * Steps.stp L - 4 * Steps.stp L) X₂) y' ∧
      ‖y n - y'‖ ≤ |Cs| * A * (D * q) * X := fun n => by
    obtain ⟨y', h1, h2⟩ := hst L hLs _ _ n _ _ (F n) A (D * q) Y₁ (fun x : Steps.NIx 𝒯 𝒩 (n : ℕ) => Steps.pReg x.2 (r - 3 * Steps.stp L) X₁) (fun x : Steps.NIx 𝒯 𝒩' (n : ℕ) => Steps.pReg x.2 (r - 3 * Steps.stp L) X₁) (u n) (hle n) (hFb n)
      (fun w w' h => StepsComp.regC_eq 𝒟 w w' h) hYY (fun w => StepsComp.regC_pt 𝒟 hr1 X₁ hfit hε0L w) (hus n)
    refine ⟨y', StepsComp.stateC_mono Em h1 hL0.le le_rfl le_rfl (by rw [hq₂]; gcongr; exact le_abs_self _) fun w => ?_, ?_⟩
    · have h3 := Steps.pReg_nbhd (w : Steps.NIx 𝒯 𝒩' (n : ℕ)).2 (r := r - 3 * Steps.stp L) (s := 4 * Steps.stp L) (t := 3 * Steps.stp L) (by positivity) (by positivity) Set.univ
      have h4 : L ^ (1 / 4 : ℝ) / 4 = 4 * Steps.stp L := by rw [hstp]; ring
      change IsingCompleteness.nbhd (L ^ (1 / 4 : ℝ) / 4) _ ⊆ _
      rw [h4]; exact h3
    · rw [hcast] at h2
      refine h2.trans ?_
      gcongr; exact le_abs_self _
  choose y' hy's hy'd using hex
  have hyo : ∀ n x, T.Occupied (y n x) := fun n x => StepsComp.blk_occ hL1 (hFb n) (u n) (fun w => (hus n).occupied w) (y n) rfl x
  have hyf : ∀ (n : Fin (P.n₀ + 1)) (x : Steps.NIx 𝒯 𝒩' (n : ℕ)), ¬ Function.Surjective x.2.fac → y n x = 0 := fun n x hx => StepsComp.blk_full 𝒟 hL1 hΨ (hFb n) (u n) (y n) rfl x hx
  have hyp : ∀ (n : Fin (P.n₀ + 1)) (z : J.W) (p : Names 𝒯 (𝒩' z) (n : ℕ)) (π : Equiv.Perm (Fin n)), (HT.reindex π (y n ⟨z, p⟩) : T.HH (Fin n)) = y n ⟨z, StepsComp.namesPerm π p⟩ := fun n z p π =>
    StepsComp.image_perm Em 𝒟 hm hb (hle n) hL1 hΨ (fun w p => hbdd 𝒯 (I.ι w) (𝒩 w) n p hfit (hle n)) v z p π (y n) rfl
  set δ := (|Cs| + Ce) * A * (D * q) * X with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hye : ∀ n : Fin (P.n₀ + 1), ‖StepsComp.endsF 𝒟 T (Steps.NIx 𝒯 𝒩' (n : ℕ)) n (y n) - y n‖ ≤ δ := fun n => by
    have h1 := hends L hLe _ _ n _ _ (F n) A (D * q) (41 / 40 * P.Y) _ (u n) (y n) (hle n) (hFb n) le_rfl (hus n) rfl
    rw [hcast] at h1
    refine h1.trans ?_
    rw [hδ]; gcongr; linarith [abs_nonneg Cs]
  have hyd : ∀ n, ‖y n - y' n‖ ≤ δ := fun n => (hy'd n).trans (by rw [hδ]; gcongr; linarith)
  -- the parts of the image
  set w : T.Fam J := ∑ n : Fin (P.n₀ + 1), Steps.syn Em 𝒟 hm hb' (hle n) (y n) with hw
  have hOw : opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v = w := by
    rw [Steps.opCut_eq_sum Em 𝒟 hm hb hb' hL1 hΨ, _root_.sum_apply]; rfl
  have hpart : ∀ m : Fin (P.n₀ + 1), ‖Steps.anaP Em 𝒟 hm hb' (hle m) w - y m‖ ≤ Ch * A * q * X := fun m => by
    have h1 := hana 𝒯 J 𝒩' hb' (r - 3 * Steps.stp L - 4 * Steps.stp L) q₂ δ Y₂ X₂ y y' hfit h𝒩' (by rw [hr]; linarith) hδ0 hyo hyf hyp hy's hyd hye m
    refine h1.trans ?_
    have h2 : Real.exp (-(c₂ / 2 * L ^ (1 / 20 : ℝ))) ≤ X := le_trans (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_rpow hL1 (by norm_num))) hnegl
    calc Ca * (δ + q₂ * Real.exp (-(c₂ / 2 * L ^ (1 / 20 : ℝ)))) ≤ Ca * (δ + q₂ * X) := by gcongr
      _ = _ := by rw [hδ, hq₂, hCh]; ring
  -- the second operator
  let O : ∀ m : Fin (P.n₀ + 1), lp (fun _ : Steps.NIx 𝒯 𝒩' (m : ℕ) => T.HH (Fin m)) 2 →L[ℂ] lp (fun _ : Steps.NIx 𝒯 𝒩'' (m : ℕ) => T.HH (Fin m)) 2 := fun m => blkOp T (fun x : Steps.NIx 𝒯 𝒩' (m : ℕ) => Steps.nbase x) L (G m)
  let Q : ∀ m : Fin (P.n₀ + 1), lp (fun _ : Steps.NIx 𝒯 𝒩'' (m : ℕ) => T.HH (Fin m)) 2 →L[ℂ] T.Fam J' := fun m => Steps.syn Em 𝒟 hm hb'' (hle m)
  have hQ : ∀ m x, ‖Q m x‖ ≤ 2 * ‖x‖ := fun m x => by
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact ContinuousLinearMap.le_of_opNorm_le _ ((Steps.syn_norm Em 𝒟 hm hb'' (hle m)).trans h2) x
  have hOn : ∀ m x, ‖O m x‖ ≤ |Cb| * A' * L ^ (1 / 50 : ℝ) * ‖x‖ := fun m x => by
    have h1 := (hCb L hL1 _ _ m _ _ (G m) A' (hle m) (hGb m)).1
    refine ContinuousLinearMap.le_of_opNorm_le _ (h1.trans ?_) x
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hA') (Real.rpow_le_rpow_of_exponent_le hL1 (Steps.growth_le P)) (by positivity) (by positivity)
  have hOO : opCut Em 𝒟 𝒯 L 𝒩' 𝒩'' Φ w = ∑ m : Fin (P.n₀ + 1), Q m (O m (Steps.anaP Em 𝒟 hm hb' (hle m) w)) := by
    rw [Steps.opCut_eq_sum Em 𝒟 hm hb' hb'' hL1 hΦ, _root_.sum_apply]; rfl
  set Z := L ^ (-((N : ℝ) + 1)) with hZ
  have hXZ : L ^ (1 / 50 : ℝ) * X ≤ Z := by
    rw [hX, hZ, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hZN : Z ≤ L ^ (-(N : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hZh : Z ≤ L ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hXh : X ≤ L ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hsum : ∀ (f : Fin (P.n₀ + 1) → T.Fam J') (B : ℝ), (∀ m, ‖f m‖ ≤ B) → ‖∑ m, f m‖ ≤ n₁ * B := fun f B hf => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => hf m).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have hstep : ‖opCut Em 𝒟 𝒯 L 𝒩' 𝒩'' Φ w - ∑ m, Q m (O m (y m))‖ ≤ n₁ * (2 * (|Cb| * Ch)) * A * A' * q * Z := by
    rw [hOO, ← Finset.sum_sub_distrib]
    refine (hsum _ (2 * (|Cb| * A' * L ^ (1 / 50 : ℝ) * (Ch * A * q * X))) fun m => ?_).trans ?_
    · rw [← map_sub, ← map_sub]
      refine (hQ m _).trans (mul_le_mul_of_nonneg_left ((hOn m _).trans ?_) (by norm_num))
      exact mul_le_mul_of_nonneg_left (hpart m) (by positivity)
    · calc _ = n₁ * (2 * (|Cb| * Ch)) * A * A' * q * (L ^ (1 / 50 : ℝ) * X) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hXZ (by positivity)
  rw [hOw]
  have p1 : 0 ≤ n₁ * (2 * (|Cb| * Ch)) := by positivity
  have p2 : 0 ≤ n₁ * (2 * ((|Cm| + |Cq|) * D)) := by positivity
  have p3 : 0 ≤ n₁ * (2 * (|Cd| * D)) := by positivity
  constructor
  · -- the product
    let B : ∀ m : Fin (P.n₀ + 1), lp (fun _ : Steps.NIx 𝒯 𝒩'' (m : ℕ) => T.HH (Fin m)) 2 := fun m => blkOp T (fun x : Steps.NIx 𝒯 𝒩 (m : ℕ) => Steps.nbase x) L (Steps.blkF 𝒟 L (Φ.comp Ψ) : Steps.NIx 𝒯 𝒩 (m : ℕ) → Steps.NIx 𝒯 𝒩'' (m : ℕ) → (Fin m → Pt) → ℂ) (u m)
    have hcomp : opCut Em 𝒟 𝒯 L 𝒩 𝒩'' (Φ.comp Ψ) v = ∑ m, Q m (B m) := by
      rw [Steps.opCut_eq_sum Em 𝒟 hm hb hb'' hL1 (StepsComp.isSym_comp hΨ hΦ), _root_.sum_apply]; rfl
    have hterm : ∀ m, ‖Q m (O m (y m)) - Q m (B m)‖ ≤ 2 * ((|Cm| + |Cq|) * D * A * A' * q * L ^ (-(1 / 2) : ℝ)) := fun m => by
      let M : lp (fun _ : Steps.NIx 𝒯 𝒩'' (m : ℕ) => T.HH (Fin m)) 2 := blkOp T (fun x : Steps.NIx 𝒯 𝒩 (m : ℕ) => Steps.nbase x) L (blkMul (G m) (F m)) (u m)
      have h1 : ‖O m (y m) - M‖ ≤ Cm * A * A' * (D * q) * L ^ (-(1 / 2) : ℝ) := hmul L hLm _ _ _ m _ _ _ (F m) (G m) A A' (D * q) (u m) (hle m) (hFb m) (hGb m) (husε₀ m)
      have h2 : ‖M - B m‖ ≤ Cq * (A * A') * (D * q) * L ^ (-((N + 2 : ℕ) : ℝ)) := hsq L hLq 𝒯 I J J' 𝒩 𝒩' 𝒩'' Ψ Φ A A' (D * q) m (u m) (hle m) hΨ hΦ hR (husε m)
      rw [hcast] at h2
      rw [← map_sub]
      refine (hQ m _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have h3 : O m (y m) - B m = (O m (y m) - M) + (M - B m) := by abel
      rw [h3]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      calc _ ≤ |Cm| * A * A' * (D * q) * L ^ (-(1 / 2) : ℝ) + |Cq| * (A * A') * (D * q) * L ^ (-(1 / 2) : ℝ) := by
            gcongr
            · exact le_abs_self _
            · exact le_abs_self _
        _ = _ := by ring
    have h1 : ‖∑ m, Q m (O m (y m)) - ∑ m, Q m (B m)‖ ≤ n₁ * (2 * ((|Cm| + |Cq|) * D * A * A' * q * L ^ (-(1 / 2) : ℝ))) := by
      rw [← Finset.sum_sub_distrib]; exact hsum _ _ hterm
    rw [hcomp]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ m, Q m (O m (y m))) _).trans ((add_le_add hstep h1).trans ?_)
    calc _ ≤ n₁ * (2 * (|Cb| * Ch)) * A * A' * q * L ^ (-(1 / 2) : ℝ) + n₁ * (2 * ((|Cm| + |Cq|) * D * A * A' * q * L ^ (-(1 / 2) : ℝ))) := by gcongr
      _ = (n₁ * (2 * (|Cb| * Ch)) + n₁ * (2 * ((|Cm| + |Cq|) * D))) * A * A' * q * L ^ (-(1 / 2) : ℝ) := by ring
      _ ≤ _ := by
        have h2 : n₁ * (2 * (|Cb| * Ch)) + n₁ * (2 * ((|Cm| + |Cq|) * D)) ≤ C := by rw [hC]; linarith
        gcongr
  · -- disjoint supports
    intro hdisj
    have hterm : ∀ m, ‖Q m (O m (y m))‖ ≤ 2 * (|Cd| * D * A * A' * q * L ^ (-(N : ℝ))) := fun m => by
      have h1 : ‖O m (y m)‖ ≤ Cd * A * A' * (D * q) * L ^ (-(N : ℝ)) := hdis L hLd _ _ _ m _ _ _ (F m) (G m) A A' (D * q) (u m) (hle m) (hFb m) (hGb m) (husε₀ m) fun w w' w'' l => StepsComp.blkF_disjoint 𝒟 hdisj w w' w'' l
      refine (hQ m _).trans (mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num))
      calc _ ≤ |Cd| * A * A' * (D * q) * L ^ (-(N : ℝ)) := by gcongr; exact le_abs_self _
        _ = _ := by ring
    have h1 := hsum _ _ hterm
    have h2 : opCut Em 𝒟 𝒯 L 𝒩' 𝒩'' Φ w = (opCut Em 𝒟 𝒯 L 𝒩' 𝒩'' Φ w - ∑ m, Q m (O m (y m))) + ∑ m, Q m (O m (y m)) := by abel
    rw [h2]
    refine (norm_add_le _ _).trans ((add_le_add hstep h1).trans ?_)
    calc _ ≤ n₁ * (2 * (|Cb| * Ch)) * A * A' * q * L ^ (-(N : ℝ)) + n₁ * (2 * (|Cd| * D * A * A' * q * L ^ (-(N : ℝ)))) := by gcongr
      _ = (n₁ * (2 * (|Cb| * Ch)) + n₁ * (2 * (|Cd| * D))) * A * A' * q * L ^ (-(N : ℝ)) := by ring
      _ ≤ _ := by
        have h3 : n₁ * (2 * (|Cb| * Ch)) + n₁ * (2 * (|Cd| * D)) ≤ C := by rw [hC]; linarith
        gcongr

end

end IsingCompleteness
