-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Steps

/-!
# The analysis maps states to states of the blocks

The errors of the single names are squared and summed; there are at most `e^{n L^{1/40}}` names for one component.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsOne
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB Steps

theorem sq_split (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]

theorem sqrt_mul_sq {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : (Real.sqrt a * x) ^ 2 = a * x ^ 2 := by rw [mul_pow, Real.sq_sqrt ha]

section general
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The part of a vector outside of a region. -/
noncomputable def tl {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x : T.HH ι) : ℝ := ‖Em.emb ι x - S.KE ω B (Em.emb ι x)‖

theorem tl_nonneg {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x : T.HH ι) : 0 ≤ tl Em B x := norm_nonneg _

theorem tl_le {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x y : T.HH ι) : tl Em B x ≤ tl Em B y + ‖x - y‖ := by
  have e : Em.emb ι x - S.KE ω B (Em.emb ι x) = (Em.emb ι y - S.KE ω B (Em.emb ι y)) + (Em.emb ι (x - y) - S.KE ω B (Em.emb ι (x - y))) := by simp only [map_sub]; abel
  unfold tl
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sub_KE_le S _ _).trans (le_of_eq ?_)) _)
  rw [(Em.emb ι).norm_map]

theorem tl_mono {ι : Type} [Fintype ι] {A B : Set (ι × Plane)} (h : A ⊆ B) (x : T.HH ι) : tl Em B x ≤ tl Em A x := norm_sub_KE_mono S h _

/-- A vector is a state if it is close to a localized vector of bounded energy. -/
theorem isState_of_approx {I : Idx} {c L Y q a b : ℝ} {B : Reg I} {v y : T.Fam I} (hq : 0 ≤ q) (ho : ∀ w, T.Occupied (v w)) (hn : ‖v‖ ≤ q) (hE : ∀ w, EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y) (y w))
    (ha0 : 0 ≤ a) (ha : ‖v - y‖ ≤ a) (hb : ∀ s : Finset I.W, ∑ w ∈ s, tl Em (B w) (y w) ^ 2 ≤ b ^ 2) (hab : 2 * (a ^ 2 + b ^ 2) ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2) : IsState Em c L Y q B v := by
  set e := q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) with he
  have he0 : 0 ≤ e := by positivity
  have h1 : a ≤ e := by nlinarith [sq_nonneg b, sq_nonneg a, abs_le_of_sq_le_sq' (show a ^ 2 ≤ e ^ 2 by nlinarith [sq_nonneg b, sq_nonneg a]) he0]
  have h2 : ∀ s : Finset I.W, ∑ w ∈ s, tl Em (B w) (v w) ^ 2 ≤ e ^ 2 := fun s => by
    have h3 : ∀ w ∈ s, tl Em (B w) (v w) ^ 2 ≤ 2 * ‖(v - y) w‖ ^ 2 + 2 * tl Em (B w) (y w) ^ 2 := fun w _ => by
      have h4 := tl_le Em (B w) (v w) (y w)
      have h5 : ‖v w - y w‖ = ‖(v - y) w‖ := by rw [lp.coeFn_sub, Pi.sub_apply]
      rw [h5] at h4
      have h6 := tl_nonneg Em (B w) (v w)
      have h7 := tl_nonneg Em (B w) (y w)
      have h8 := (pow_le_pow_left₀ h6 h4 2).trans (sq_split _ _)
      linarith
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h8 := (fam_sum_sq_le (v - y) s).trans (pow_le_pow_left₀ (norm_nonneg _) ha 2)
    linarith [hb s]
  have hs : Summable fun w => tl Em (B w) (v w) ^ 2 := summable_of_sum_le (fun w => sq_nonneg _) h2
  exact ⟨ho, ⟨y, hE, ha.trans h1⟩, hn, hs, hs.tsum_le_of_sum_le h2⟩

/-- The tails of a state. -/
theorem state_tail {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) (s : Finset I.W) : ∑ w ∈ s, tl Em (B w) (v w) ^ 2 ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2 :=
  (h.summable.sum_le_tsum s fun _ _ => sq_nonneg _).trans h.tail

theorem state_nonneg {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) : 0 ≤ q := (norm_nonneg v).trans h.norm

/-- The occupied approximant with bounded energies. -/
theorem state_low {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) : ∃ u : T.Fam I, (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y) (u w)) ∧
    ‖v - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by
  obtain ⟨u, hu, hvu⟩ := h.energy
  let U : T.Fam I := famMap T (fun w => (T.occ : T.HH (I.ι w) →L[ℂ] T.HH (I.ι w))) u
  have hU : ∀ w, U w = T.occ (u w) := fun w => famMap_apply zero_le_one (fun w x => by rw [one_mul]; exact occ_norm_le T _ x) u w
  refine ⟨U, fun w => ?_, le_trans (fam_norm_le (norm_nonneg _) fun s => ?_) hvu⟩
  · rw [hU]; exact ⟨occupied_occ T _ _, occ_energies (hu w)⟩
  · refine le_trans (Finset.sum_le_sum fun w _ => ?_) (fam_sum_sq_le (v - u) s)
    rw [lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, hU, ← show T.occ (v w) = v w from h.occupied w, ← map_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      have := occ_norm_le T _ (v w - u w)
      rwa [show T.occ (v w) = v w from h.occupied w]) 2

end general

/-! ### Numbers of names -/

section count
variable {𝒯 : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n : ℕ}

theorem card_names : (Fintype.card (Names 𝒯 (ι := ι) 𝒩 n) : ℝ) ≤ (𝒩.card : ℝ) ^ n := by
  classical
  have h : Fintype.card (Names 𝒯 (ι := ι) 𝒩 n) ≤ Fintype.card (Fin n → 𝒩) :=
    Fintype.card_le_of_injective (fun (p : Names 𝒯 𝒩 n) (i : Fin n) => (⟨p.1 i, p.2.2 i⟩ : 𝒩)) fun p q h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h
  exact_mod_cast h

theorem card_names_le {L : ℝ} (h : (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) (hL : 0 ≤ L) {N₀ : ℕ} (hn : n ≤ N₀) : (Fintype.card (Names 𝒯 (ι := ι) 𝒩 n) : ℝ) ≤ Real.exp (N₀ * L ^ (1 / 40 : ℝ)) := by
  have h0 : 0 ≤ L ^ (1 / 40 : ℝ) := by positivity
  calc _ ≤ (𝒩.card : ℝ) ^ n := card_names
    _ ≤ Real.exp (L ^ (1 / 40 : ℝ)) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) h n
    _ = Real.exp (n * L ^ (1 / 40 : ℝ)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h0)

/-- Exponentially small errors beat the numbers of names. -/
theorem ev_state (K N c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ err L ≤ Real.exp (-(c * L ^ (1 / 20 : ℝ))) ∧ K * Real.exp (N * L ^ (1 / 40 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ^ 2 ≤ Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by
  filter_upwards [ev_dom c (1 / 11) (1 / 20) (by norm_num) (by norm_num), ev_dom ((|K| + |N|) / c) (1 / 20) (1 / 40) (by norm_num) (by norm_num)] with L h1 h2
  have hL : 1 ≤ L := h1.1
  have hlog := Real.log_nonneg hL
  have hX : 0 ≤ L ^ (1 / 40 : ℝ) := by positivity
  refine ⟨hL, Real.exp_le_exp.2 (neg_le_neg (le_trans (mul_le_mul_of_nonneg_left (by linarith) hc.le) h1.2)), ?_⟩
  have h3 : |K| + N * L ^ (1 / 40 : ℝ) ≤ c * L ^ (1 / 20 : ℝ) := by
    have h4 := mul_le_mul_of_nonneg_left h2.2 hc.le
    have e : c * ((|K| + |N|) / c * (1 + Real.log L + L ^ (1 / 40 : ℝ))) = (|K| + |N|) * (1 + Real.log L + L ^ (1 / 40 : ℝ)) := by field_simp
    rw [e] at h4
    refine le_trans ?_ h4
    have h5 : N * L ^ (1 / 40 : ℝ) ≤ |N| * L ^ (1 / 40 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self N) hX
    nlinarith [abs_nonneg K, abs_nonneg N, mul_nonneg (abs_nonneg K) hlog, mul_nonneg (abs_nonneg N) hlog, mul_nonneg (abs_nonneg K) hX]
  calc K * Real.exp (N * L ^ (1 / 40 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ^ 2 ≤ Real.exp |K| * Real.exp (N * L ^ (1 / 40 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ^ 2 := by
        gcongr; exact le_exp_abs K
    _ = Real.exp (|K| + N * L ^ (1 / 40 : ℝ) + 2 * -(c * L ^ (1 / 20 : ℝ))) := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1
    _ ≤ Real.exp (2 * -(c / 2 * L ^ (1 / 20 : ℝ))) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1

end count

/-! ### The analysis of a state -/

section ana
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The first step does not change occupied vectors with energies where the cutoff is one. -/
theorem ends_id (hm : P.m = T.m) {ι : Type} [Fintype ι] {Y' : ℝ} (hY : Y' ≤ 41 / 40 * P.Y) {y : T.HH ι} (ho : T.Occupied y) (hE : EnergiesIn (T.stepH ι) (Set.Iic Y') y) : 𝒟.ends T ι y = y := by
  unfold OpData.ends ScalingLimit.ecut
  rw [ContinuousLinearMap.comp_apply, show T.occ y = y from ho]
  split_ifs with h
  · rfl
  · have hne : Nonempty ι := not_isEmpty_iff.1 h
    obtain ⟨Λ, hΛ⟩ := 𝒟.φ_gevrey
    have hm0 := P.m_pos
    exact funOf_id (by linarith) hΛ (fun E h1 h2 => 𝒟.φ_one E (by rw [hm]; exact h1) (h2.trans hY)) ho hE

/-- The criterion for families of clusters, written with plain square summable families. -/
theorem pts_state {W : Type} {n : ℕ} {c L Y q a b : ℝ} {B : W → Set (Fin n × Plane)} {v y : lp (fun _ : W => T.HH (Fin n)) 2} (hq : 0 ≤ q) (ho : ∀ w, T.Occupied (v w)) (hn : ‖v‖ ≤ q)
    (hE : ∀ w, EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) (y w)) (ha0 : 0 ≤ a) (ha : ‖v - y‖ ≤ a) (hb : ∀ s : Finset W, ∑ w ∈ s, tl Em (B w) (y w) ^ 2 ≤ b ^ 2)
    (hab : 2 * (a ^ 2 + b ^ 2) ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2) : IsState Em c L Y q (I := Idx.pts W n) B v :=
  isState_of_approx Em (I := Idx.pts W n) hq ho hn hE ha0 ha hb hab

/-- The analysis with values in plain square summable families. -/
noncomputable def anaP {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) : T.Fam I →L[ℂ] lp (fun _ : NIx 𝒯 𝒩 n => T.HH (Fin n)) 2 := ana Em 𝒟 hm h hn

theorem anaP_apply {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (v : T.Fam I) (x : NIx 𝒯 𝒩 n) :
    (anaP Em 𝒟 hm h hn v) x = Em.part x.2.fac x.2.cell (𝒟.ends T (I.ι x.1) (v x.1)) := rfl

theorem anaP_norm {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (v : T.Fam I) : ‖anaP Em 𝒟 hm h hn v‖ ≤ Real.sqrt (2 * n.factorial) * ‖v‖ :=
  (ana Em 𝒟 hm h hn).le_of_opNorm_le (ana_norm Em 𝒟 hm h hn) v

set_option maxHeartbeats 1600000 in
/-- **The analysis of a state is a state** for the blocks. -/
theorem ana_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (hb : FrameB Em P.n₀ 𝒩) (n : ℕ) (hn : n ≤ P.n₀)
    (r Y' q : ℝ) (X : Set Plane) (v : T.Fam I), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → 3 * stp L ≤ r → Y' ≤ 41 / 40 * P.Y → IsState Em c L Y' q (fun w => inner 𝒯 (𝒩 w) r X) v →
      IsState Em (c / 2) L (gain L * Y') (Real.sqrt (2 * P.n₀.factorial) * q) (I := Idx.pts (NIx 𝒯 𝒩 n) n) (fun x => pReg x.2 (r - 3 * stp L) (Metric.cthickening (3 * stp L) X)) (ana Em 𝒟 hm hb hn v) := by
  set N₀ := P.n₀ with hN₀
  set f₀ : ℝ := 2 * N₀.factorial with hf₀
  have hf1 : 1 ≤ f₀ := by
    have : (1 : ℝ) ≤ N₀.factorial := by exact_mod_cast N₀.factorial_pos
    rw [hf₀]; linarith
  set K : ℝ := 2 * ((2 * f₀ + 2 * 400) + (2 ^ N₀ * 4) ^ 2 * 4) with hK
  have hK0 : 0 ≤ K := by positivity
  filter_upwards [part_state Em hIn hω N₀ 𝒟.ε₁ (41 / 40 * P.Y), ev_state K N₀ c hc] with L hpart hnum
  intro 𝒯 I 𝒩 hb n hn r Y' q X v hfit hcard hr hY hv
  obtain ⟨hL1, herr, hexp⟩ := hnum
  have hL0 : 0 ≤ L := by linarith
  have hq := state_nonneg Em hv
  obtain ⟨u, hu, hvu⟩ := state_low Em hv
  set e := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  set M := Real.exp (N₀ * L ^ (1 / 40 : ℝ)) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  -- the approximants
  choose y hyo hyE hyn hyd hyt using fun x : NIx 𝒯 𝒩 n => hpart 𝒯 (I.ι x.1) (𝒩 x.1) n x.2 r Y' (tl Em (inner 𝒯 (𝒩 x.1) r X) (u x.1)) X (u x.1) hfit (hcard x.1) hn hr hY (hu x.1).1 (hu x.1).2 le_rfl
  have hun : ‖u‖ ≤ 2 * q := by
    have h1 := norm_sub_le v (v - u)
    rw [sub_sub_cancel] at h1
    nlinarith [hv.norm]
  have hcn : ∀ w, (Fintype.card (Names 𝒯 (𝒩 w) n) : ℝ) ≤ M := fun w => card_names_le (hcard w) hL0 hn
  -- sums over names of terms that depend on the component only
  have hsum : ∀ (s : Finset (NIx 𝒯 𝒩 n)) (g : I.W → ℝ) (G : ℝ), (∀ w, 0 ≤ g w) → (∀ s' : Finset I.W, ∑ w ∈ s', g w ≤ G) → ∑ x ∈ s, g x.1 ≤ M * G := fun s g G hg hG => by
    obtain ⟨s', hs'⟩ := sum_sigma_le s (fun x => g x.1) fun x => hg _
    refine hs'.trans ?_
    calc ∑ w ∈ s', ∑ _p : Names 𝒯 (𝒩 w) n, g w ≤ ∑ w ∈ s', M * g w := Finset.sum_le_sum fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hcn w) (hg w)
      _ ≤ M * G := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hG s') (by linarith)
  have hu2 : ∀ s' : Finset I.W, ∑ w ∈ s', ‖u w‖ ^ 2 ≤ 4 * q ^ 2 := fun s' => (fam_sum_sq_le u s').trans (by nlinarith [norm_nonneg u, pow_le_pow_left₀ (norm_nonneg u) hun 2])
  have hut : ∀ s' : Finset I.W, ∑ w ∈ s', tl Em (inner 𝒯 (𝒩 w) r X) (u w) ^ 2 ≤ 4 * (q * e) ^ 2 := fun s' => by
    have h1 : ∀ w ∈ s', tl Em (inner 𝒯 (𝒩 w) r X) (u w) ^ 2 ≤ 2 * tl Em (inner 𝒯 (𝒩 w) r X) (v w) ^ 2 + 2 * ‖(v - u) w‖ ^ 2 := fun w _ => by
      have h2 := tl_le Em (inner 𝒯 (𝒩 w) r X) (u w) (v w)
      rw [norm_sub_rev, show ‖v w - u w‖ = ‖(v - u) w‖ by rw [lp.coeFn_sub, Pi.sub_apply]] at h2
      exact (pow_le_pow_left₀ (tl_nonneg Em _ _) h2 2).trans (sq_split _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h4 := state_tail Em hv s'
    have h5 := (fam_sum_sq_le (v - u) s').trans (pow_le_pow_left₀ (norm_nonneg _) hvu 2)
    linarith
  -- the family of the approximants
  have hyS : ∀ s : Finset (NIx 𝒯 𝒩 n), ∑ x ∈ s, ‖y x‖ ^ 2 ≤ M * (16 * q ^ 2) := fun s => by
    have h1 : ∀ x ∈ s, ‖y x‖ ^ 2 ≤ 4 * ‖u x.1‖ ^ 2 := fun x _ => by
      calc ‖y x‖ ^ 2 ≤ (2 * ‖u x.1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hyn x) 2
        _ = 4 * ‖u x.1‖ ^ 2 := by ring
    have h2 := hsum s (fun w => 4 * ‖u w‖ ^ 2) (16 * q ^ 2) (fun w => by positivity) fun s' => by
      rw [← Finset.mul_sum]; linarith [hu2 s']
    exact (Finset.sum_le_sum h1).trans h2
  let y' : lp (fun _ : NIx 𝒯 𝒩 n => T.HH (Fin n)) 2 := ⟨y, fam_mem hyS⟩
  have hnf : (n.factorial : ℝ) ≤ N₀.factorial := by exact_mod_cast Nat.factorial_le hn
  have hana : ∀ v, ‖anaP Em 𝒟 hm hb hn v‖ ≤ Real.sqrt f₀ * ‖v‖ := fun v =>
    (anaP_norm Em 𝒟 hm hb hn v).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by rw [hf₀]; linarith)) (norm_nonneg _))
  -- the distance
  have hdist : ‖anaP Em 𝒟 hm hb hn v - y'‖ ≤ Real.sqrt ((2 * f₀ + 2 * 400) * M) * (q * e) := by
    refine fam_norm_le (by positivity) fun s => ?_
    have h1 : ∀ x ∈ s, ‖(anaP Em 𝒟 hm hb hn v - y') x‖ ^ 2 ≤ 2 * ‖(anaP Em 𝒟 hm hb hn (v - u)) x‖ ^ 2 + 2 * (fun w => (2 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) + 6 * err L * ‖u w‖) ^ 2) x.1 := fun x _ => by
      have h2 : (anaP Em 𝒟 hm hb hn v - y') x = (anaP Em 𝒟 hm hb hn (v - u)) x + (Em.part x.2.fac x.2.cell (u x.1) - y x) := by
        have h3 : (anaP Em 𝒟 hm hb hn u) x = Em.part x.2.fac x.2.cell (u x.1) := by rw [anaP_apply, ends_id 𝒟 hm hY (hu x.1).1 (hu x.1).2]
        have h4 : (anaP Em 𝒟 hm hb hn v - y') x = anaP Em 𝒟 hm hb hn v x - y x := rfl
        have h5 : anaP Em 𝒟 hm hb hn (v - u) x = anaP Em 𝒟 hm hb hn v x - anaP Em 𝒟 hm hb hn u x := by rw [map_sub]; rfl
        rw [h4, h5, h3]; abel
      rw [h2]
      have h4 := norm_add_le ((anaP Em 𝒟 hm hb hn (v - u)) x) (Em.part x.2.fac x.2.cell (u x.1) - y x)
      have h5 := pow_le_pow_left₀ (norm_nonneg _) (h4.trans (add_le_add_right (hyd x) _)) 2
      exact h5.trans (sq_split _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 : ∑ x ∈ s, ‖(anaP Em 𝒟 hm hb hn (v - u)) x‖ ^ 2 ≤ f₀ * (q * e) ^ 2 := by
      refine (fam_sum_sq_le _ s).trans ?_
      have h3 := (hana (v - u)).trans (mul_le_mul_of_nonneg_left hvu (Real.sqrt_nonneg _))
      calc _ ≤ (Real.sqrt f₀ * (q * e)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h3 : ∑ x ∈ s, (fun w => (2 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) + 6 * err L * ‖u w‖) ^ 2) x.1 ≤ M * (400 * (q * e) ^ 2) := by
      refine hsum s (fun w => (2 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) + 6 * err L * ‖u w‖) ^ 2) (400 * (q * e) ^ 2) (fun w => sq_nonneg _) fun s' => ?_
      have h4 : ∀ w ∈ s', (2 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) + 6 * err L * ‖u w‖) ^ 2 ≤ 8 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) ^ 2 + 72 * e ^ 2 * ‖u w‖ ^ 2 := fun w _ => by
        have h5 : err L * ‖u w‖ ≤ e * ‖u w‖ := mul_le_mul_of_nonneg_right herr (norm_nonneg _)
        have h6 := tl_nonneg Em (inner 𝒯 (𝒩 w) r X) (u w)
        have h7 : 0 ≤ err L * ‖u w‖ := mul_nonneg (err_pos L).le (norm_nonneg _)
        calc _ ≤ (2 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) + 6 * (e * ‖u w‖)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          _ ≤ _ := (sq_split _ _).trans (le_of_eq (by ring))
      refine (Finset.sum_le_sum h4).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h8 := mul_le_mul_of_nonneg_left (hu2 s') (show 0 ≤ 72 * e ^ 2 by positivity)
      nlinarith [hut s', sq_nonneg (q * e)]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h4 : f₀ * (q * e) ^ 2 ≤ f₀ * M * (q * e) ^ 2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hM1) (sq_nonneg _)
    nlinarith [sq_nonneg (q * e)]
  refine pts_state Em (v := anaP Em 𝒟 hm hb hn v) (y := y') (a := Real.sqrt ((2 * f₀ + 2 * 400) * M) * (q * e)) (b := Real.sqrt ((2 ^ N₀ * 4) ^ 2 * 4 * M) * (q * e)) (by positivity) (fun x => part_occupied Em _ _ _) ?_ hyE (by positivity) hdist (fun s => ?_) ?_
  · exact (hana v).trans (mul_le_mul_of_nonneg_left hv.norm (Real.sqrt_nonneg _))
  · have h0 : ∀ x ∈ s, tl Em (pReg x.2 (r - 3 * stp L) (Metric.cthickening (3 * stp L) X)) (y x) ^ 2 ≤ (2 ^ N₀ * (4 * err L) * ‖u x.1‖) ^ 2 := fun x _ => pow_le_pow_left₀ (tl_nonneg Em _ _) (hyt x) 2
    refine (Finset.sum_le_sum h0).trans ((hsum s (fun w => (2 ^ N₀ * (4 * err L) * ‖u w‖) ^ 2) ((2 ^ N₀ * 4) ^ 2 * 4 * (q * e) ^ 2) (fun w => sq_nonneg _) fun s' => ?_).trans (le_of_eq ?_))
    · have h1 : ∀ w ∈ s', (2 ^ N₀ * (4 * err L) * ‖u w‖) ^ 2 ≤ (2 ^ N₀ * 4) ^ 2 * e ^ 2 * ‖u w‖ ^ 2 := fun w _ => by
        have h2 := pow_le_pow_left₀ (err_pos L).le herr 2
        calc _ = (2 ^ N₀ * 4) ^ 2 * err L ^ 2 * ‖u w‖ ^ 2 := by ring
          _ ≤ _ := by gcongr
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      calc _ ≤ (2 ^ N₀ * 4) ^ 2 * e ^ 2 * (4 * q ^ 2) := mul_le_mul_of_nonneg_left (hu2 s') (by positivity)
        _ = _ := by ring
    · rw [sqrt_mul_sq (by positivity)]; ring
  · have s1 : (Real.sqrt f₀ * q * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ)))) ^ 2 = f₀ * q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by rw [mul_assoc, sqrt_mul_sq (by linarith)]; ring
    rw [s1, sqrt_mul_sq (by positivity), sqrt_mul_sq (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg q)
    have h2 : 0 ≤ q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by positivity
    calc 2 * ((2 * f₀ + 2 * 400) * M * (q * e) ^ 2 + (2 ^ N₀ * 4) ^ 2 * 4 * M * (q * e) ^ 2) = q ^ 2 * (K * M * e ^ 2) := by rw [hK]; ring
      _ ≤ q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := h1
      _ ≤ f₀ * q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by rw [mul_assoc]; exact le_mul_of_one_le_left h2 hf1

end ana

end StepsOne
end IsingCompleteness
