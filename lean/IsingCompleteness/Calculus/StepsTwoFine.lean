-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoTile

/-!
# Two cuttings: the parts of a state on the finer cells

`FSt`: a family `v` that is close to a family `u` of occupied vectors on the finer cells. Its parts are a state for the blocks (`fine_state`), and moved coarse parts are sums of moved pieces up to square summable, exponentially small errors (`fine_motion`).
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

section fine
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The family `v` of size `q` is close to the family `u` of occupied vectors on the cells of `𝒯₁`. -/
structure FSt (c L q : ℝ) (𝒯₁ : Cutting) {I : Idx} (𝒩₁ : ∀ w : I.W, Finset (I.ι w × 𝒯₁.Z)) (v u : T.Fam I) : Prop where
  size : 0 ≤ q
  norm : ‖v‖ ≤ q
  near : ‖v - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))
  occ : ∀ w, T.Occupied (u w)
  tails : ∀ s : Finset I.W, ∑ w ∈ s, tw_tl Em (inn 𝒯₁ (𝒩₁ w) (L ^ (1 / 3 : ℝ) / 16)) (u w) ^ 2 ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2

theorem FSt.norm_u {c L q : ℝ} {𝒯₁ : Cutting} {I : Idx} {𝒩₁ : ∀ w : I.W, Finset (I.ι w × 𝒯₁.Z)} {v u : T.Fam I} (h : FSt Em c L q 𝒯₁ 𝒩₁ v u) (hc : 0 ≤ c) (hL : 0 ≤ L) : ‖u‖ ≤ 2 * q := by
  have h1 := norm_sub_le v (v - u)
  rw [sub_sub_cancel] at h1
  have h2 : Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h3 := h.near.trans (mul_le_of_le_one_right h.size h2)
  linarith [h.norm]

/-- Numbers for sums over the names. -/
theorem ev_fine (K a N c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ err L ≤ Real.exp (-(c * L ^ (1 / 20 : ℝ))) ∧ K * Real.exp (N * L ^ (1 / 40 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ^ 2 ≤ Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 ∧
    L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 3 : ℝ) / 16 - 3 * stp L ∧ 3 * stp L ≤ L ^ (1 / 3 : ℝ) / 16 ∧ a ≤ L ^ (1 / 100 : ℝ) := by
  filter_upwards [ev_dom c (1 / 11) (1 / 20) (by norm_num) (by norm_num), tw_ev_exp K N c (1 / 20) (1 / 40) hc (by norm_num) (by norm_num), ev_dom 1000 (1 / 3) (1 / 4) (by norm_num) (by norm_num),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).eventually_ge_atTop a] with L h1 h2 h5 h6
  have hL : 1 ≤ L := h1.1
  have hlog := Real.log_nonneg hL
  have h4' : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
  have h11 : 1000 * L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 3 : ℝ) := by nlinarith [h5.2]
  have hs : stp L = L ^ (1 / 4 : ℝ) / 16 := rfl
  refine ⟨hL, Real.exp_le_exp.2 (neg_le_neg (le_trans (mul_le_mul_of_nonneg_left (by linarith) hc.le) h1.2)), ?_, by rw [hs]; linarith, by rw [hs]; linarith, h6⟩
  have e1 : Real.exp (-(c * L ^ (1 / 20 : ℝ))) = Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h7 := h2.2
  have h8 := sq_nonneg (Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))))
  calc K * Real.exp (N * L ^ (1 / 40 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ^ 2 = (K * Real.exp (N * L ^ (1 / 40 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by rw [← e1]; ring
    _ ≤ 1 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := mul_le_mul_of_nonneg_right h7 h8
    _ = _ := one_mul _

variable {P : CalcParam} (𝒟 : OpData P)

theorem tw_sqrt_sq {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : (Real.sqrt a * x) ^ 2 = a * x ^ 2 := by rw [mul_pow, Real.sq_sqrt ha]

/-- The criterion for families of clusters, written with plain square summable families. -/
theorem tw_pts_state {W : Type} {n : ℕ} {c L Y q a b : ℝ} {B : W → Set (Fin n × Plane)} {v y : lp (fun _ : W => T.HH (Fin n)) 2} (hq : 0 ≤ q) (ho : ∀ w, T.Occupied (v w)) (hn : ‖v‖ ≤ q)
    (hE : ∀ w, EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) (y w)) (ha : ‖v - y‖ ≤ a) (hb : ∀ s : Finset W, ∑ w ∈ s, tw_tl Em (B w) (y w) ^ 2 ≤ b ^ 2)
    (hab : 2 * (a ^ 2 + b ^ 2) ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2) : IsState Em c L Y q (I := Idx.pts W n) B v :=
  tw_isState Em (I := Idx.pts W n) hq ho hn hE ha hb hab

/-- The analysis with values in plain square summable families. -/
noncomputable def tw_anaP {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) : T.Fam I →L[ℂ] lp (fun _ : NIx 𝒯 𝒩 n => T.HH (Fin n)) 2 := ana Em 𝒟 hm h hn

theorem tw_anaP_apply {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (v : T.Fam I) (x : NIx 𝒯 𝒩 n) :
    (tw_anaP Em 𝒟 hm h hn v) x = Em.part x.2.fac x.2.cell (𝒟.ends T (I.ι x.1) (v x.1)) := rfl

theorem tw_anaP_norm {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (v : T.Fam I) : ‖tw_anaP Em 𝒟 hm h hn v‖ ≤ Real.sqrt (2 * n.factorial) * ‖v‖ :=
  (ana Em 𝒟 hm h hn).le_of_opNorm_le (ana_norm Em 𝒟 hm h hn) v

/-- The approximation of one part. -/
theorem fine_approx (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {N₀ : ℕ} {ε A₁ b L : ℝ} (hT : TileE Em N₀ ε A₁ b L) (g₁ : L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 3 : ℝ) / 16 - 3 * stp L) (g₂ : 3 * stp L ≤ L ^ (1 / 3 : ℝ) / 16)
    {𝒯₁ : Cutting} (hfit : 𝒯₁.Fits (ε * L) (L ^ (1 / 3 : ℝ))) {ι : Type} [Fintype ι] {𝒩₁ : Finset (ι × 𝒯₁.Z)} (hcard : (𝒩₁.card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ))) {n : ℕ} (hn : n ≤ N₀) {F : ℝ → ℝ} {b' : ℝ} (hF : Cl T.m A₁ L b' F) (hb' : b' ≤ b) (hb0 : 0 ≤ b')
    (u u' : T.HH ι) (hu' : ‖u'‖ ≤ ‖u‖) (hends : Nonempty ι → u' = funOf F (T.stepH ι) u) (x : Names 𝒯₁ (ι := ι) 𝒩₁ n) :
    ∃ y : T.HH (Fin n), EnergiesIn (T.stepH (Fin n)) (Set.Iic b') y ∧ ‖y‖ ≤ 2 * ‖u‖ ∧ ‖Em.part x.fac x.cell u' - y‖ ≤ 2 * tw_tl Em (inn 𝒯₁ 𝒩₁ (L ^ (1 / 3 : ℝ) / 16)) u + 6 * err L * ‖u‖ ∧
      tw_tl Em (innN x (L ^ (1 / 4 : ℝ))) y ≤ 2 ^ N₀ * (4 * err L) * ‖u‖ := by
  have hm0 := T.m_pos
  have her := err_pos L
  set r := L ^ (1 / 3 : ℝ) / 16 with hr
  have ht := tw_tl_nonneg Em (inn 𝒯₁ 𝒩₁ r) u
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · have : IsEmpty (Fin n) := by rw [hn0]; infer_instance
    refine ⟨_, empty_energies hb0 _, (part_norm hT x hfit hn _).trans (mul_le_mul_of_nonneg_left hu' (by norm_num)), by rw [sub_self, norm_zero]; positivity, ?_⟩
    unfold tw_tl
    rw [empty_local, sub_self, norm_zero]; positivity
  · have hne : Nonempty ι := ⟨x.fac ⟨0, hn0⟩⟩
    obtain ⟨⟨Λ, h1, h2, h3⟩, h4⟩ := hF
    have hv1 : Em.emb _ u' = funOf F (KH1 S ω ι) (Em.emb _ u) := by rw [hends hne, emb_funOf Em (by positivity) h3]
    have hc' : (𝒩₁.card : ℝ) ≤ (N₀ + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ)) := hcard.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]))
    obtain ⟨ζ, -, -, -, -, -, -, hP⟩ := tile_piece hIn hω hT (θ := id) (𝒯 := 𝒯₁) (𝒯₁ := 𝒯₁) (fun d => subset_rfl) hfit hfit hc' hn x ⟨⟨Λ, h1, h2, h3⟩, h4⟩ hb' (r := r) g₂ hv1 (δ := tw_tl Em (inn 𝒯₁ 𝒩₁ r) u) le_rfl
    rw [(Em.emb _).norm_map] at hP
    exact ⟨_, hP.low, hP.norm, hP.near, (tw_tl_mono Em ((inn_mono g₁).trans (inn_id x 𝒩₁ (L ^ (1 / 4 : ℝ)))) _).trans hP.tail⟩

set_option maxHeartbeats 1600000 in
/-- **The parts of the family are a state for the blocks** of the finer cutting. -/
theorem fine_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (ε A₁ b : ℝ) (hb : T.m ≤ b) (c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯₁ : Cutting) (I : Idx) (𝒩₁ : ∀ w : I.W, Finset (I.ι w × 𝒯₁.Z)) (hb₁ : FrameB Em P.n₀ 𝒩₁)
    (n : ℕ) (hn : n ≤ P.n₀) (q b' : ℝ) (F : ℝ → ℝ) (v u : T.Fam I), 𝒯₁.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩₁ w).card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ))) → FSt Em c L q 𝒯₁ 𝒩₁ v u → Cl T.m A₁ L b' F → b' ≤ b → 0 ≤ b' →
      (∀ w, Nonempty (I.ι w) → 𝒟.ends T (I.ι w) (u w) = funOf F (T.stepH (I.ι w)) (u w)) →
        IsState Em (c / 2) L b' (Real.sqrt (2 * P.n₀.factorial) * q) (I := Idx.pts (NIx 𝒯₁ 𝒩₁ n) n) (fun x => innN x.2 (L ^ (1 / 4 : ℝ))) (ana Em 𝒟 hm hb₁ hn v) := by
  have hm0 := T.m_pos
  set N₀ := P.n₀ with hN₀
  set f₀ : ℝ := 2 * N₀.factorial with hf₀
  have hf1 : 1 ≤ f₀ := by
    have : (1 : ℝ) ≤ N₀.factorial := by exact_mod_cast N₀.factorial_pos
    rw [hf₀]; linarith
  set K : ℝ := 2 * ((2 * f₀ + 2 * 400) + (2 ^ N₀ * 4) ^ 2 * 4) with hK
  have hK0 : 0 ≤ K := by positivity
  filter_upwards [ev_tileE Em hIn hω N₀ ε A₁ b (by linarith), ev_fine K 0 (2 * N₀) c hc] with L hT hnum
  obtain ⟨hL1, herr, hexp, g₁, g₂, -⟩ := hnum
  intro 𝒯₁ I 𝒩₁ hb₁ n hn q b' F v u hfit hcard hv hF hb' hb0 hends
  have hL0 : 0 ≤ L := by linarith
  have hq := hv.size
  have hvu := hv.near
  set e := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with he
  have he0 : 0 < e := Real.exp_pos _
  set M := Real.exp (2 * N₀ * L ^ (1 / 40 : ℝ)) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have her := err_pos L
  set r := L ^ (1 / 3 : ℝ) / 16 with hr
  -- the approximants
  have hpart : ∀ x : NIx 𝒯₁ 𝒩₁ n, ∃ y : T.HH (Fin n), EnergiesIn (T.stepH (Fin n)) (Set.Iic b') y ∧ ‖y‖ ≤ 2 * ‖u x.1‖ ∧ ‖Em.part x.2.fac x.2.cell (𝒟.ends T (I.ι x.1) (u x.1)) - y‖ ≤ 2 * tw_tl Em (inn 𝒯₁ (𝒩₁ x.1) r) (u x.1) + 6 * err L * ‖u x.1‖ ∧
      tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) y ≤ 2 ^ N₀ * (4 * err L) * ‖u x.1‖ := fun x =>
    fine_approx Em hIn hω hT g₁ g₂ hfit (hcard x.1) hn hF hb' hb0 (u x.1) _ (ends_norm_le 𝒟 _ _) (hends x.1) x.2
  choose y hyE hyn hyd hyt using hpart
  have hun : ‖u‖ ≤ 2 * q := hv.norm_u Em hc.le hL0
  have hcn : ∀ w, (Fintype.card (Names 𝒯₁ (𝒩₁ w) n) : ℝ) ≤ M := fun w => tw_card_le (hcard w) hL0 (by norm_num) hn
  -- sums over names of terms that depend on the component only
  have hsum : ∀ (s : Finset (NIx 𝒯₁ 𝒩₁ n)) (g : I.W → ℝ) (G : ℝ), (∀ w, 0 ≤ g w) → (∀ s' : Finset I.W, ∑ w ∈ s', g w ≤ G) → ∑ x ∈ s, g x.1 ≤ M * G := fun s g G hg hG => by
    obtain ⟨s', hs'⟩ := sum_sigma_le s (fun x => g x.1) fun x => hg _
    refine hs'.trans ?_
    calc ∑ w ∈ s', ∑ _p : Names 𝒯₁ (𝒩₁ w) n, g w ≤ ∑ w ∈ s', M * g w := Finset.sum_le_sum fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hcn w) (hg w)
      _ ≤ M * G := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hG s') (by linarith)
  have hu2 : ∀ s' : Finset I.W, ∑ w ∈ s', ‖u w‖ ^ 2 ≤ 4 * q ^ 2 := fun s' => (fam_sum_sq_le u s').trans (by nlinarith [norm_nonneg u, pow_le_pow_left₀ (norm_nonneg u) hun 2])
  -- the family of the approximants
  have hyS : ∀ s : Finset (NIx 𝒯₁ 𝒩₁ n), ∑ x ∈ s, ‖y x‖ ^ 2 ≤ M * (16 * q ^ 2) := fun s => by
    have h1 : ∀ x ∈ s, ‖y x‖ ^ 2 ≤ 4 * ‖u x.1‖ ^ 2 := fun x _ => by
      calc ‖y x‖ ^ 2 ≤ (2 * ‖u x.1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hyn x) 2
        _ = 4 * ‖u x.1‖ ^ 2 := by ring
    have h2 := hsum s (fun w => 4 * ‖u w‖ ^ 2) (16 * q ^ 2) (fun w => by positivity) fun s' => by
      rw [← Finset.mul_sum]; linarith [hu2 s']
    exact (Finset.sum_le_sum h1).trans h2
  let y' : lp (fun _ : NIx 𝒯₁ 𝒩₁ n => T.HH (Fin n)) 2 := ⟨y, fam_mem hyS⟩
  have hnf : (n.factorial : ℝ) ≤ N₀.factorial := by exact_mod_cast Nat.factorial_le hn
  have hana : ∀ v, ‖tw_anaP Em 𝒟 hm hb₁ hn v‖ ≤ Real.sqrt f₀ * ‖v‖ := fun v =>
    (tw_anaP_norm Em 𝒟 hm hb₁ hn v).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by rw [hf₀]; linarith)) (norm_nonneg _))
  -- the distance
  have hdist : ‖tw_anaP Em 𝒟 hm hb₁ hn v - y'‖ ≤ Real.sqrt ((2 * f₀ + 2 * 400) * M) * (q * e) := by
    refine fam_norm_le (by positivity) fun s => ?_
    have h1 : ∀ x ∈ s, ‖(tw_anaP Em 𝒟 hm hb₁ hn v - y') x‖ ^ 2 ≤ 2 * ‖(tw_anaP Em 𝒟 hm hb₁ hn (v - u)) x‖ ^ 2 + 2 * (fun w => (2 * tw_tl Em (inn 𝒯₁ (𝒩₁ w) r) (u w) + 6 * err L * ‖u w‖) ^ 2) x.1 := fun x _ => by
      have h2 : (tw_anaP Em 𝒟 hm hb₁ hn v - y') x = (tw_anaP Em 𝒟 hm hb₁ hn (v - u)) x + (Em.part x.2.fac x.2.cell (𝒟.ends T (I.ι x.1) (u x.1)) - y x) := by
        have h3 : (tw_anaP Em 𝒟 hm hb₁ hn u) x = Em.part x.2.fac x.2.cell (𝒟.ends T (I.ι x.1) (u x.1)) := tw_anaP_apply Em 𝒟 hm hb₁ hn u x
        have h4 : (tw_anaP Em 𝒟 hm hb₁ hn v - y') x = tw_anaP Em 𝒟 hm hb₁ hn v x - y x := rfl
        have h5 : tw_anaP Em 𝒟 hm hb₁ hn (v - u) x = tw_anaP Em 𝒟 hm hb₁ hn v x - tw_anaP Em 𝒟 hm hb₁ hn u x := by rw [map_sub]; rfl
        rw [h4, h5, h3]; abel
      rw [h2]
      have h4 := norm_add_le ((tw_anaP Em 𝒟 hm hb₁ hn (v - u)) x) (Em.part x.2.fac x.2.cell (𝒟.ends T (I.ι x.1) (u x.1)) - y x)
      have h5 := pow_le_pow_left₀ (norm_nonneg _) (h4.trans (add_le_add_right (hyd x) _)) 2
      exact h5.trans (tw_sq_add _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 : ∑ x ∈ s, ‖(tw_anaP Em 𝒟 hm hb₁ hn (v - u)) x‖ ^ 2 ≤ f₀ * (q * e) ^ 2 := by
      refine (fam_sum_sq_le _ s).trans ?_
      have h3 := (hana (v - u)).trans (mul_le_mul_of_nonneg_left hvu (Real.sqrt_nonneg _))
      calc _ ≤ (Real.sqrt f₀ * (q * e)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h3 : ∑ x ∈ s, (fun w => (2 * tw_tl Em (inn 𝒯₁ (𝒩₁ w) r) (u w) + 6 * err L * ‖u w‖) ^ 2) x.1 ≤ M * (400 * (q * e) ^ 2) := by
      refine hsum s (fun w => (2 * tw_tl Em (inn 𝒯₁ (𝒩₁ w) r) (u w) + 6 * err L * ‖u w‖) ^ 2) (400 * (q * e) ^ 2) (fun w => sq_nonneg _) fun s' => ?_
      have h4 : ∀ w ∈ s', (2 * tw_tl Em (inn 𝒯₁ (𝒩₁ w) r) (u w) + 6 * err L * ‖u w‖) ^ 2 ≤ 8 * tw_tl Em (inn 𝒯₁ (𝒩₁ w) r) (u w) ^ 2 + 72 * e ^ 2 * ‖u w‖ ^ 2 := fun w _ => by
        have h5 : err L * ‖u w‖ ≤ e * ‖u w‖ := mul_le_mul_of_nonneg_right herr (norm_nonneg _)
        have h6 := tw_tl_nonneg Em (inn 𝒯₁ (𝒩₁ w) r) (u w)
        have h7 : 0 ≤ err L * ‖u w‖ := mul_nonneg her.le (norm_nonneg _)
        calc _ ≤ (2 * tw_tl Em (inn 𝒯₁ (𝒩₁ w) r) (u w) + 6 * (e * ‖u w‖)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          _ ≤ _ := (tw_sq_add _ _).trans (le_of_eq (by ring))
      refine (Finset.sum_le_sum h4).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h8 := mul_le_mul_of_nonneg_left (hu2 s') (show 0 ≤ 72 * e ^ 2 by positivity)
      nlinarith [hv.tails s', sq_nonneg (q * e)]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h4 : f₀ * (q * e) ^ 2 ≤ f₀ * M * (q * e) ^ 2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hM1) (sq_nonneg _)
    nlinarith [sq_nonneg (q * e)]
  refine tw_pts_state Em (v := tw_anaP Em 𝒟 hm hb₁ hn v) (y := y') (a := Real.sqrt ((2 * f₀ + 2 * 400) * M) * (q * e)) (b := Real.sqrt ((2 ^ N₀ * 4) ^ 2 * 4 * M) * (q * e)) (by positivity) (fun x => part_occupied Em _ _ _) ?_ hyE hdist (fun s => ?_) ?_
  · exact (hana v).trans (mul_le_mul_of_nonneg_left hv.norm (Real.sqrt_nonneg _))
  · have h0 : ∀ x ∈ s, tw_tl Em (innN x.2 (L ^ (1 / 4 : ℝ))) (y x) ^ 2 ≤ (2 ^ N₀ * (4 * err L) * ‖u x.1‖) ^ 2 := fun x _ => pow_le_pow_left₀ (tw_tl_nonneg Em _ _) (hyt x) 2
    refine (Finset.sum_le_sum h0).trans ((hsum s (fun w => (2 ^ N₀ * (4 * err L) * ‖u w‖) ^ 2) ((2 ^ N₀ * 4) ^ 2 * 4 * (q * e) ^ 2) (fun w => sq_nonneg _) fun s' => ?_).trans (le_of_eq ?_))
    · have h1 : ∀ w ∈ s', (2 ^ N₀ * (4 * err L) * ‖u w‖) ^ 2 ≤ (2 ^ N₀ * 4) ^ 2 * e ^ 2 * ‖u w‖ ^ 2 := fun w _ => by
        have h2 := pow_le_pow_left₀ her.le herr 2
        calc _ = (2 ^ N₀ * 4) ^ 2 * err L ^ 2 * ‖u w‖ ^ 2 := by ring
          _ ≤ _ := by gcongr
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      calc _ ≤ (2 ^ N₀ * 4) ^ 2 * e ^ 2 * (4 * q ^ 2) := mul_le_mul_of_nonneg_left (hu2 s') (by positivity)
        _ = _ := by ring
    · rw [tw_sqrt_sq (by positivity)]; ring
  · have s1 : (Real.sqrt f₀ * q * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ)))) ^ 2 = f₀ * q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by rw [mul_assoc, tw_sqrt_sq (by linarith)]; ring
    rw [s1, tw_sqrt_sq (by positivity), tw_sqrt_sq (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg q)
    have h2 : 0 ≤ q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by positivity
    calc 2 * ((2 * f₀ + 2 * 400) * M * (q * e) ^ 2 + (2 ^ N₀ * 4) ^ 2 * 4 * M * (q * e) ^ 2) = q ^ 2 * (K * M * e ^ 2) := by rw [hK]; ring
      _ ≤ q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := h1
      _ ≤ f₀ * q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by rw [mul_assoc]; exact le_mul_of_one_le_left h2 hf1

end fine

end Steps
end IsingCompleteness
