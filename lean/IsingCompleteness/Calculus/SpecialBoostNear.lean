-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostSyn
public import IsingCompleteness.Calculus.StepsComp

/-!
# Families of parts near states

`Nr`: for every number of clusters a family of parts that is near a state on the cells. Such families are the parts of their synthesis (`nr_ana`), they stay such families under the motions (`nr_V`) and under the blocks of symbols (`nr_blk`), and the synthesis commutes with the motions on them (`nr_syn`).
-/

@[expose] public section

namespace IsingCompleteness.Bst
open Steps StepsComp LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

/-! ### Numbers -/

/-- Exponentially small. -/
noncomputable abbrev xp (c L : ℝ) : ℝ := Real.exp (-(c * L ^ (1 / 20 : ℝ)))

theorem xp_mono {c c' L : ℝ} (h : c' ≤ c) (hL : 0 ≤ L) : xp c L ≤ xp c' L := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h (by positivity)))

section defs
variable {S : ScalingSequence} (T : ScalingLimit S) (P : CalcParam) {𝒯 : Cutting} {I : Idx}

/-- Families of parts with every number of clusters. -/
abbrev Prt (𝒩 : Lists 𝒯 I) : Type := ∀ n : Fin (P.n₀ + 1), lp (fun _ : NIx 𝒯 𝒩 (n : ℕ) => T.HH (Fin n)) 2

variable {T P} {𝒩 : Lists 𝒯 I}

/-- The parts are symmetric in the clusters. -/
def Pm (w : Prt T P 𝒩) : Prop := ∀ (n : Fin (P.n₀ + 1)) (z : I.W) (p : Names 𝒯 (𝒩 z) (n : ℕ)) (π : Equiv.Perm (Fin n)), (HT.reindex π (w n ⟨z, p⟩) : T.HH (Fin n)) = w n ⟨z, namesPerm π p⟩

/-- The moved parts. -/
noncomputable def mv (L : ℝ) (j : Fin 2) (τ : ℝ) (w : Prt T P 𝒩) : Prt T P 𝒩 := fun n => VL T (NIx 𝒯 𝒩 (n : ℕ)) n L (Spc.bpar j τ) (w n)

variable {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The parts `w` are near the state `y`. -/
structure Nr (c L Y q δ r : ℝ) (w y : Prt T P 𝒩) : Prop where
  occ : ∀ n x, T.Occupied (w n x)
  full : ∀ (n : Fin (P.n₀ + 1)) (x : NIx 𝒯 𝒩 (n : ℕ)), ¬Function.Surjective x.2.fac → w n x = 0
  st : ∀ n : Fin (P.n₀ + 1), IsState Em c L Y q (I := Idx.pts (NIx 𝒯 𝒩 (n : ℕ)) n) (fun x => pReg x.2 r Set.univ) (y n)
  near : ∀ n, ‖w n - y n‖ ≤ δ

theorem Nr.q_nonneg {c L Y q δ r : ℝ} {w y : Prt T P 𝒩} (h : Nr Em c L Y q δ r w y) : 0 ≤ q := Steps.state_nonneg Em (h.st 0)

theorem Nr.δ_nonneg {c L Y q δ r : ℝ} {w y : Prt T P 𝒩} (h : Nr Em c L Y q δ r w y) : 0 ≤ δ := (norm_nonneg _).trans (h.near 0)

end defs

theorem fin_le {P : CalcParam} (n : Fin (P.n₀ + 1)) : (n : ℕ) ≤ P.n₀ := Nat.lt_succ_iff.1 n.2

/-! ### The synthesis and the analysis -/

section main
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

theorem ends_near (hm : P.m = T.m) {W : Type} {n : ℕ} {c L Y q δ : ℝ} {B : W → Set (Fin n × Plane)} {w y : lp (fun _ : W => T.HH (Fin n)) 2} (hc : 0 ≤ c) (hL : 0 ≤ L) (hY : Y ≤ 41 / 40 * P.Y) (h : IsState Em c L Y q (I := Idx.pts W n) B y) (hw : ‖w - y‖ ≤ δ) :
    ‖endsF 𝒟 T W n w - w‖ ≤ 2 * (δ + q * xp c L) := by
  obtain ⟨u, hu, hyu, -, -⟩ := pts_approx Em (by positivity) h
  have e1 : endsF 𝒟 T W n u = u := lp.ext (funext fun x => by rw [endsF_apply]; exact Steps.ends_id 𝒟 hm hY (hu x).1 (hu x).2)
  have h1 : ‖w - u‖ ≤ δ + q * xp c L := by
    have e2 : w - u = (w - y) + (y - u) := by abel
    rw [e2]; exact (norm_add_le _ _).trans (add_le_add hw hyu)
  have e3 : endsF 𝒟 T W n w - w = endsF 𝒟 T W n (w - u) - (w - u) := by rw [map_sub, e1]; abel
  rw [e3]
  refine (norm_sub_le _ _).trans ?_
  linarith [endsF_norm 𝒟 (w - u)]

/-- **The parts of the synthesis are the parts.** -/
theorem nr_ana (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (hb : FrameB Em P.n₀ 𝒩) (r q δ Y : ℝ) (w y : Prt T P 𝒩),
    𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → Short L 𝒩 → 2 * stp L ≤ r → Y ≤ 41 / 40 * P.Y → Nr Em c L Y q δ r w y → Pm w →
      ∀ m : Fin (P.n₀ + 1), ‖Steps.anaP Em 𝒟 hm hb (fin_le m) (∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (w n)) - w m‖ ≤ C * (δ + q * xp (c / 2) L) := by
  obtain ⟨Ca, hCa, h⟩ := StepsComp.ana_syn Em 𝒟 hIn hω hm c hc
  refine ⟨4 * Ca, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with L h hL1
  intro 𝒯 I 𝒩 hb r q δ Y w y hfit h𝒩 hr hY hw hp m
  have hL0 : 0 ≤ L := by linarith
  have hq := hw.q_nonneg
  have hδ := hw.δ_nonneg
  have hE : xp c L ≤ xp (c / 2) L := xp_mono (by linarith) hL0
  have hE0 : 0 < xp c L := Real.exp_pos _
  have hE1 : 0 < xp (c / 2) L := Real.exp_pos _
  have h1 := h 𝒯 I 𝒩 hb r q (2 * (δ + q * xp c L)) Y Set.univ w y hfit h𝒩 hr (by positivity) hw.occ hw.full hp hw.st (fun n => (hw.near n).trans (by nlinarith)) (fun n => ends_near Em 𝒟 hm hc.le hL0 hY (hw.st n) (hw.near n)) m
  refine le_trans h1 ?_
  have h2 : q * xp c L ≤ q * xp (c / 2) L := mul_le_mul_of_nonneg_left hE hq
  have h3 : 0 ≤ q * xp (c / 2) L := by positivity
  calc _ ≤ Ca * (4 * (δ + q * xp (c / 2) L)) := mul_le_mul_of_nonneg_left (by change 2 * (δ + q * xp c L) + q * xp (c / 2) L ≤ _; linarith) hCa
    _ = _ := by ring

/-! ### The motions -/

theorem VL_boost {W : Type} {n : ℕ} {L : ℝ} (hL : 0 < L) (j : Fin 2) (τ : ℝ) (v : PlB T W n) : VL T W n L (Spc.bpar j τ) v = T.boostStep (Idx.pts W n) j L τ v :=
  lp.ext (funext fun x => (Spc.boostStep_apply (T := T) (Idx.pts W n) j hL τ v x).symm)

theorem pm_mv {𝒯 : Cutting} {I : Idx} {𝒩 : Lists 𝒯 I} {w : Prt T P 𝒩} (h : Pm w) (L : ℝ) (j : Fin 2) (τ : ℝ) : Pm (mv L j τ w) := fun n z p π => by
  change (HT.reindex π (V₁c T n L (Spc.bpar j τ) (w n ⟨z, p⟩)) : T.HH (Fin n)) = V₁c T n L (Spc.bpar j τ) (w n ⟨z, namesPerm π p⟩)
  rw [← h n z p π]
  exact reindex_map (T := T) π (fun _ => T.expo 0 L (Spc.bpar j τ)) (w n ⟨z, p⟩)

include 𝒟 in
/-- **Moved parts are near moved states.** -/
theorem nr_V (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∃ c' > 0, ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (r q δ Y τ : ℝ) (j : Fin 2) (w y : Prt T P 𝒩),
    (∀ z, ∀ p ∈ 𝒩 z, 𝒯.D p.2 ⊆ {x | dist x 0 ≤ L ^ (1 + 2 * P.δ)}) → 0 ≤ r → |τ| ≤ 1 → Y ≤ 201 / 200 * P.Y → Nr Em c L Y q δ r w y →
      Nr Em c' L ((1 + L ^ (-(1 / 2) : ℝ)) * Y) q δ (r - L ^ (1 / 4 : ℝ)) (mv L j τ w) (mv L j τ y) := by
  obtain ⟨c', hc', L₀, h⟩ := Spc.boost_state Em hIn hω hm 𝒟 c hc
  refine ⟨c', hc', ?_⟩
  filter_upwards [eventually_ge_atTop L₀, eventually_gt_atTop 0] with L hL hL0
  intro 𝒯 I 𝒩 r q δ Y τ j w y hcell hr hτ hY hw
  refine ⟨fun n x => ?_, fun n x hx => ?_, fun n => ?_, fun n => ?_⟩
  · exact (Spc.occ_expoN (0 : Fin n → Plane) L (fun _ => Spc.bpar j τ) (w n x)).trans (congrArg _ (hw.occ n x))
  · change V₁c T n L (Spc.bpar j τ) (w n x) = 0
    rw [hw.full n x hx, map_zero]
  · have h1 := h L hL (Idx.pts (NIx 𝒯 𝒩 (n : ℕ)) n) (fun x => pReg x.2 r Set.univ) (y n) Y q τ j (fun x z hz => hcell x.1 _ (x.2.2.2 z.1) (pReg_sub x.2 hr _ hz)) hY hτ (hw.st n)
    have e : mv L j τ y n = T.boostStep (Idx.pts (NIx 𝒯 𝒩 (n : ℕ)) n) j L τ (y n) := VL_boost hL0 j τ (y n)
    rw [e]
    exact stateC_mono Em h1 hL0.le le_rfl le_rfl le_rfl fun x => StepsOne.pReg_nb x.2
  · have e : mv L j τ w n - mv L j τ y n = VL T (NIx 𝒯 𝒩 (n : ℕ)) n L (Spc.bpar j τ) (w n - y n) := (map_sub (VL T (NIx 𝒯 𝒩 (n : ℕ)) n L (Spc.bpar j τ)) (w n) (y n)).symm
    rw [e, VL_norm]; exact hw.near n

theorem full_eq {𝒯 : Cutting} {I : Idx} {𝒩 : Lists 𝒯 I} {n : ℕ} {y : Pl T (NIx 𝒯 𝒩 n) n} (h : ∀ x, ¬Function.Surjective x.2.fac → y x = 0) : Steps.full 𝒩 n y = y := by
  classical
  refine lp.ext (funext fun x => ?_)
  rw [Steps.full_apply]
  split_ifs with hx
  · rfl
  · exact (h x hx).symm

theorem sum_fin_le {V : Type} [NormedAddCommGroup V] {f : Fin (P.n₀ + 1) → V} {B : ℝ} (hf : ∀ m, ‖f m‖ ≤ B) : ‖∑ m, f m‖ ≤ (P.n₀ + 1) * B := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => hf m).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl

/-- **The synthesis of moved parts is the moved synthesis**, for parts near states. -/
theorem nr_syn (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∃ C c' : ℝ, 0 ≤ C ∧ 0 < c' ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (hb : FrameB Em P.n₀ 𝒩) (r q δ Y τ : ℝ) (j : Fin 2) (w y : Prt T P 𝒩),
    𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → Short L 𝒩 → (∀ z, ∀ p ∈ 𝒩 z, 𝒯.D p.2 ⊆ {x | dist x 0 ≤ L ^ (1 + 2 * P.δ)}) → 2 * stp L + L ^ (1 / 4 : ℝ) ≤ r → |τ| ≤ 1 → Y ≤ 81 / 80 * P.Y → Nr Em c L Y q δ r w y →
      ‖∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (mv L j τ w n) - T.boostStep I j L τ (∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (w n))‖ ≤ C * (δ + q * xp c' L) := by
  obtain ⟨C₁, c', hC₁, hc', h⟩ := syn_V Em 𝒟 hIn hω hm c hc
  refine ⟨(P.n₀ + 1) * (4 + C₁), c', by positivity, hc', ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with L h hL0
  intro 𝒯 I 𝒩 hb r q δ Y τ j w y hfit h𝒩 hcell hr hτ hY hw
  have hq := hw.q_nonneg
  have hδ := hw.δ_nonneg
  have h2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hE0 : 0 < xp c' L := Real.exp_pos _
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine (sum_fin_le (B := (4 + C₁) * (δ + q * xp c' L)) fun n => ?_).trans (le_of_eq (by ring))
  have h1 := h 𝒯 I 𝒩 hb n (fin_le n) r q Y τ j (y n) hfit h𝒩 hcell hr hτ hY (hw.st n)
  have hsyn := Steps.synP_norm Em 𝒟 hm hb (fin_le n)
  have hfw : Steps.full 𝒩 n (w n) = w n := full_eq (hw.full n)
  have hfv : Steps.full 𝒩 n (mv L j τ w n) = mv L j τ w n := full_eq fun x hx => by
    change V₁c T n L (Spc.bpar j τ) (w n x) = 0
    rw [hw.full n x hx, map_zero]
  set d := w n - y n with hd
  have e1 : Steps.synP Em 𝒟 hm hb (fin_le n) (mv L j τ w n) - T.boostStep I j L τ (Steps.synP Em 𝒟 hm hb (fin_le n) (w n)) =
      (Steps.synP Em 𝒟 hm hb (fin_le n) (Steps.full 𝒩 n (VL T (NIx 𝒯 𝒩 (n : ℕ)) n L (Spc.bpar j τ) d)) - T.boostStep I j L τ (Steps.synP Em 𝒟 hm hb (fin_le n) (Steps.full 𝒩 n d))) +
        (Steps.synP Em 𝒟 hm hb (fin_le n) (Steps.full 𝒩 n (VL T (NIx 𝒯 𝒩 (n : ℕ)) n L (Spc.bpar j τ) (y n))) - T.boostStep I j L τ (Steps.synP Em 𝒟 hm hb (fin_le n) (Steps.full 𝒩 n (y n)))) := by
    conv_lhs => rw [← hfw, ← hfv]
    rw [hfw]
    have e2 : mv L j τ w n = VL T (NIx 𝒯 𝒩 (n : ℕ)) n L (Spc.bpar j τ) d + VL T (NIx 𝒯 𝒩 (n : ℕ)) n L (Spc.bpar j τ) (y n) := by
      rw [← map_add, hd, sub_add_cancel]; rfl
    have e3 : Steps.synP Em 𝒟 hm hb (fin_le n) (w n) = Steps.synP Em 𝒟 hm hb (fin_le n) (Steps.full 𝒩 n d) + Steps.synP Em 𝒟 hm hb (fin_le n) (Steps.full 𝒩 n (y n)) := by
      rw [← map_add, ← map_add, hd, sub_add_cancel, hfw]
    rw [e2, e3]
    simp only [map_add]; abel
  have hdn : ‖d‖ ≤ δ := hw.near n
  have h3 : ‖Steps.synP Em 𝒟 hm hb (fin_le n) (Steps.full 𝒩 n (VL T (NIx 𝒯 𝒩 (n : ℕ)) n L (Spc.bpar j τ) d))‖ ≤ 2 * δ := by
    refine (hsyn _).trans (mul_le_mul h2 ((Steps.full_norm 𝒩 n _).trans ?_) (norm_nonneg _) (by norm_num))
    exact (VL_norm T _ n L _ d).le.trans hdn
  have h4 : ‖T.boostStep I j L τ (Steps.synP Em 𝒟 hm hb (fin_le n) (Steps.full 𝒩 n d))‖ ≤ 2 * δ := by
    rw [Spc.boostStep_norm I j hL0]
    exact (hsyn _).trans (mul_le_mul h2 ((Steps.full_norm 𝒩 n _).trans hdn) (norm_nonneg _) (by norm_num))
  rw [e1]
  have h5 : 0 ≤ C₁ * δ := mul_nonneg hC₁ hδ
  have h6 : 0 ≤ q * xp c' L := by positivity
  calc _ ≤ (2 * δ + 2 * δ) + C₁ * q * xp c' L := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h3 h4)) h1)
    _ ≤ _ := by nlinarith

end main

end IsingCompleteness.Bst
