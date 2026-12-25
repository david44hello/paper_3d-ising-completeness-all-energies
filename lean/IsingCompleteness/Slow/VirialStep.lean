-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.VirialTowerFacts

/-!
# The virial estimate in one unit of time

`Env` holds the facts about the operators and the towers for one large time `t`. `one_step` is the lower bound for the change of `A(v) = ∑_k [ψ_k]_k(v)` in one unit of time.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Virial

/-! ### Sums -/

theorem telescope {p p' q e : ℕ → ℝ} {d : ℕ → ℕ → ℝ} (n : ℕ) (h1 : ∀ k < n, q k - p k = d k k - d k (k + 1)) (h2 : ∀ k < n, |p' k - q k| ≤ e k) (h3 : ∀ k < n, |d k (k + 1) - d (k + 1) (k + 1)| ≤ e k) :
    d 0 0 - d n n - 2 * ∑ k ∈ Finset.range n, e k ≤ ∑ k ∈ Finset.range n, p' k - ∑ k ∈ Finset.range n, p k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k hk => h1 k (by omega)) (fun k hk => h2 k (by omega)) fun k hk => h3 k (by omega)
    have a1 := h1 n (by omega)
    have a2 := abs_le.1 (h2 n (by omega))
    have a3 := abs_le.1 (h3 n (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [a2.1, a3.1, a3.2, a2.2]

theorem chain {y e : ℕ → ℝ} (n : ℕ) (h : ∀ k < n, |y k - y (k + 1)| ≤ e k) : y 0 ≤ y n + ∑ k ∈ Finset.range n, e k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih fun k hk => h k (by omega)
    have a := (abs_le.1 (h n (by omega))).2
    rw [Finset.sum_range_succ]
    linarith

theorem sum_dyadic_le {L : ℝ} (hL : 1 ≤ L) (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k * L ≤ 2 ^ n * L := by
  induction n with
  | zero => simp; linarith
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith

theorem sum_dyadic_rpow {L a : ℝ} (hL : 1 ≤ L) (ha : 0 < a) (n : ℕ) : ∑ k ∈ Finset.range n, (2 ^ k * L) ^ (-a) ≤ (1 - (2 : ℝ) ^ (-a))⁻¹ * L ^ (-a) := by
  have h1 : ∀ k : ℕ, ((2 : ℝ) ^ k * L) ^ (-a) = ((2 : ℝ) ^ (-a)) ^ k * L ^ (-a) := fun k => by
    rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_natCast 2 k, ← Real.rpow_natCast ((2 : ℝ) ^ (-a)) k, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ)]
  simp only [h1]
  rw [← Finset.sum_mul]
  have h2 : (2 : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h3 : 0 ≤ (2 : ℝ) ^ (-a) := by positivity
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
  rw [← tsum_geometric_of_lt_one h3 h2]
  exact (summable_geometric_of_lt_one h3 h2).sum_le_tsum _ fun k _ => by positivity

theorem step_arith {pp d₀ dn sg E k₀ y₀ q cst cst' C₁ g a b x : ℝ} (t1 : d₀ - dn - 2 * sg ≤ pp) (m8 : -E ≤ d₀ + -2 * k₀ + C₁ * y₀ + cst) (g6 : cst ≤ cst') (g5 : C₁ * y₀ ≤ C₁ * (q + g * a + sg)) (d1 : dn ≤ x + g * a)
    (d3 : x ≤ C₁ * q + g * b) : 2 * k₀ - 2 * C₁ * q - ((2 + C₁) * sg + cst' + E + C₁ * (g * a) + g * a + g * b) ≤ pp := by
  linarith

section
variable {Z : Cut} {P : CalcParam} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- The value at the threshold `2^k L`. -/
noncomputable def vl (𝒞 : Calculus Em P) (Z : Cut) (C₃ L : ℝ) (N : ℕ) (X : ℝ) (B : Reg Idx.one) (k : ℕ) (f : ∀ n, (Fin n → Pt) → ℝ) (v : T.Fam Idx.one) : ℝ := valT 𝒞 (2 ^ k * L) (tw 𝒞 Z C₃ L (2 ^ k * L) N X B) f v

/-- The facts for one large time. -/
structure Env (𝒞 : Calculus Em P) (Z : Cut) (K : ℕ → ℝ) (s C₃ D L Df Dg Dop D' ρ lam t eps : ℝ) (N : ℕ) (X : ℝ) (B : Reg Idx.one) : Prop where
  s_nn : 0 ≤ s
  L_one : 1 ≤ L
  D_nn : 0 ≤ D
  Df_nn : 0 ≤ Df
  Dg_nn : 0 ≤ Dg
  Dop_nn : 0 ≤ Dop
  D'_nn : 0 ≤ D'
  eps_nn : 0 ≤ eps
  lam_eq : nextScale L X = lam
  G_one : 1 ≤ Gf lam
  G_two : Gf lam ≤ 2
  room : ∀ M ≥ L, ScaleFacts C₃ D P.δ 1 M
  ball : Ball X B
  tower : ∀ k, TowerFacts Em P D L (2 ^ k * L) X B (tw 𝒞 Z C₃ L (2 ^ k * L) N X B).reg (tw 𝒞 Z C₃ L (2 ^ k * L) N X B).map
  half : ∀ M ≥ L, 2 * eps + 4 * D / M ^ 3 ≤ 1
  eps_one : eps ≤ 1
  fb1 : FormBounds 𝒞 K s 1 Df L
  fb2 : FormBounds 𝒞 K s ρ Dg lam
  opn : ∀ M ≥ L, ∀ (I : Idx) (B : Reg I) (A : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s M A f → IsCell M B → ‖𝒞.op M B (dg I f)‖ ≤ Dop * A
  lin : ∀ M ≥ L, ∀ (I : Idx) (B : Reg I) (x : T.Fam I) (A A' : ℝ) (f g : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s M A f → RF P.m P.Y K s M A' g → IsCell M B →
    qf 𝒞 M B (fun n l => f n l + g n l) x = qf 𝒞 M B f x + qf 𝒞 M B g x ∧ ∀ a : ℝ, qf 𝒞 M B (fun n l => a * f n l) x = a * qf 𝒞 M B f x
  thr : ∀ (k : ℕ) (v u : T.Fam Idx.one) (d : ℝ), 0 ≤ d → TS Em P L (2 ^ k * L) X B u → ‖v - u‖ ≤ d → Ed D (2 ^ k * L) lam d ≤ 1 → ∀ (A : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s (2 * (2 ^ k * L)) A f →
    |valT 𝒞 (2 ^ k * L) (tw 𝒞 Z C₃ L (2 ^ k * L) N X B) f v - valT 𝒞 (2 * (2 ^ k * L)) (tw 𝒞 Z C₃ L (2 * (2 ^ k * L)) N X B) f v| ≤ D' * A * ((2 ^ k * L) ^ (-(1 / 2) : ℝ) + Ed D (2 ^ k * L) lam d)

/-- `v` is near the state `w`, for all scales. -/
structure NearS (Em : T.Embedding ω) (P : CalcParam) (L ρ lam t eps X : ℝ) (B : Reg Idx.one) (v w : T.Fam Idx.one) : Prop where
  ts : ∀ k : ℕ, 2 ^ k * L < lam → TS Em P L (2 ^ k * L) X B w
  st : ∀ M, lam ≤ M → M ≤ t → IsState Em ρ M (P.Y / 2) 4 B w
  near : ‖v - w‖ ≤ eps

/-- The error at the scale `2^k L`. -/
noncomputable def err (U H L lam eps : ℝ) (k : ℕ) : ℝ := U * (2 ^ k * L) ^ (-(1 / 2) : ℝ) + H * (lam ^ (-(1 / 4) : ℝ) * (2 ^ k * L) ^ (-(1 / 4) : ℝ)) + H * ((2 ^ k * L) * eps)

theorem scell_of_ball {C₃ D δ r M : ℝ} (hM : 0 ≤ M) (hF : ScaleFacts C₃ D δ r M) {I : Idx} {B : Reg I} (hB : Ball (Real.exp (M ^ (1 / 100 : ℝ))) B) : SCell M B := by
  have h1 := hF.room'
  have h2 : Real.exp (M ^ (1 / 100 : ℝ)) ≤ Real.exp ((2 * M) ^ (1 / 100 : ℝ)) := Real.exp_le_exp.2 (Real.rpow_le_rpow hM (by linarith) (by norm_num))
  have h3 : 0 ≤ M ^ (1 / 4 : ℝ) := Real.rpow_nonneg hM _
  exact ⟨hB.isCell (by linarith), hB.nbhd.isCell (by linarith)⟩

variable {𝒞} {K : ℕ → ℝ} {s C₃ D L Df Dg Dop D' ρ lam t eps X : ℝ} {N : ℕ} {B : Reg Idx.one} {v v' w w' : T.Fam Idx.one}

theorem Env.L_le (_h : Env 𝒞 Z K s C₃ D L Df Dg Dop D' ρ lam t eps N X B) (k : ℕ) : L ≤ 2 ^ k * L := le_mul_of_one_le_left (by linarith [_h.L_one]) (one_le_pow₀ one_le_two)

theorem Env.scell (h : Env 𝒞 Z K s C₃ D L Df Dg Dop D' ρ lam t eps N X B) (k : ℕ) : SCell (2 ^ k * L) (tw 𝒞 Z C₃ L (2 ^ k * L) N X B).reg :=
  scell_of_ball (by linarith [h.L_le k, h.L_one]) (h.room _ (h.L_le k)) (h.tower k).ball

theorem Env.scell' (h : Env 𝒞 Z K s C₃ D L Df Dg Dop D' ρ lam t eps N X B) {M : ℝ} (hM : lam ≤ M) (hL : L ≤ M) : SCell M B :=
  scell_of_ball (by linarith [h.L_one]) (h.room _ hL) (ball_next h.L_one (h.lam_eq.trans_le hM) h.ball)

theorem Env.vl_nil (h : Env 𝒞 Z K s C₃ D L Df Dg Dop D' ρ lam t eps N X B) {k : ℕ} (hk : lam ≤ 2 ^ k * L) (f : ∀ n, (Fin n → Pt) → ℝ) (v : T.Fam Idx.one) : vl 𝒞 Z C₃ L N X B k f v = qf 𝒞 (2 ^ k * L) B f v := by
  unfold vl
  rw [tw_nil 𝒞 (h.lam_eq.trans_le hk)]
  rfl

/-- The image of the tower is near a state. -/
theorem Env.near (h : Env 𝒞 Z K s C₃ D L Df Dg Dop D' ρ lam t eps N X B) (hv : NearS Em P L ρ lam t eps X B v w) {k : ℕ} (hk : 2 ^ k * L < lam) :
    Near Em P 1 (2 ^ k * L) (2 * eps + 4 * D / (2 ^ k * L) ^ 3) (tw 𝒞 Z C₃ L (2 ^ k * L) N X B).reg ((tw 𝒞 Z C₃ L (2 ^ k * L) N X B).map v) := by
  obtain ⟨x, x', hx, -, h1, -, -⟩ := (h.tower k).pair v v w w eps ‖w - T.evolF Idx.one 1 w‖ h.eps_nn (norm_nonneg _) (hv.ts k hk) (hv.ts k hk) hv.near hv.near le_rfl
  refine ⟨x, hx, h1.trans ?_⟩
  rw [h.lam_eq]
  exact Ed_le h.D_nn (by linarith [h.L_le k, h.L_one]) h.eps_nn h.G_two

theorem Env.bound (h : Env 𝒞 Z K s C₃ D L Df Dg Dop D' ρ lam t eps N X B) (hv : NearS Em P L ρ lam t eps X B v w) {k : ℕ} (hkt : 2 ^ k * L ≤ t) {A : ℝ} {f : ∀ n, (Fin n → Pt) → ℝ} (hf : RF P.m P.Y K s (2 ^ k * L) A f) :
    |vl 𝒞 Z C₃ L N X B k f v| ≤ 25 * Dop * A := by
  have hA := hf.amp
  have key : ∀ (I : Idx) (B : Reg I) (x : T.Fam I), IsCell (2 ^ k * L) B → ‖x‖ ≤ 5 → |qf 𝒞 (2 ^ k * L) B f x| ≤ 25 * Dop * A := fun I B x hB hx => by
    refine (qf_le 𝒞 _ B f x).trans ?_
    have h1 := h.opn _ (h.L_le k) I B A f hf hB
    have h2 := mul_nonneg h.Dop_nn hA
    calc _ ≤ (Dop * A) * 5 ^ 2 := by gcongr
      _ = _ := by ring
  rcases lt_or_ge (2 ^ k * L) lam with hk | hk
  · exact key _ _ _ (h.scell k).1 ((h.near hv hk).norm_le (h.half _ (h.L_le k)))
  · rw [h.vl_nil hk]
    exact key _ _ _ (h.scell' hk (h.L_le k)).1 (Near.norm_le ⟨w, hv.st _ hk hkt, hv.near⟩ h.eps_one)

theorem rpow_split {M lam : ℝ} (hlam : 0 < lam) (hM : lam ≤ M) : M ^ (-(1 / 2) : ℝ) ≤ lam ^ (-(1 / 4) : ℝ) * M ^ (-(1 / 4) : ℝ) := by
  have hM0 : 0 < M := by linarith
  have h1 : M ^ (-(1 / 2) : ℝ) = M ^ (-(1 / 4) : ℝ) * M ^ (-(1 / 4) : ℝ) := by rw [← Real.rpow_add hM0]; norm_num
  rw [h1]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hlam hM (by norm_num)) (Real.rpow_nonneg hM0.le _)

theorem inv_cube_le {M : ℝ} (hM : 1 ≤ M) : M * (1 / M ^ 3) ≤ M ^ (-(1 / 2) : ℝ) ∧ 1 / M ≤ M ^ (-(1 / 2) : ℝ) ∧ 1 / M ^ 3 ≤ M ^ (-(1 / 2) : ℝ) ∧ M * M ^ (-(3 / 2) : ℝ) = M ^ (-(1 / 2) : ℝ) := by
  have hM0 : 0 < M := by linarith
  have h1 : 1 / M ≤ M ^ (-(1 / 2) : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have h2 : M * (1 / M ^ 3) ≤ 1 / M := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hM0]
    nlinarith [mul_pos hM0 hM0, mul_nonneg (mul_pos hM0 hM0).le (sub_nonneg.2 hM)]
  have h3 : 1 / M ^ 3 ≤ 1 / M := one_div_le_one_div_of_le hM0 (le_self_pow₀ hM (by norm_num))
  refine ⟨h2.trans h1, h1, h3.trans h1, ?_⟩
  nth_rewrite 1 [← Real.rpow_one M]
  rw [← Real.rpow_add hM0]
  norm_num

/-- One step in time at the scale `2^k L`. -/
theorem Env.step (h : Env 𝒞 Z K s C₃ D L Df Dg Dop D' ρ lam t eps N X B) (hlam : 0 < lam) (hv : NearS Em P L ρ lam t eps X B v w) (hv' : NearS Em P L ρ lam t eps X B v' w') (he : ‖w' - T.evolF Idx.one 1 w‖ ≤ 2 * eps)
    {k : ℕ} (hkt : 2 ^ k * L ≤ t) {f : ∀ n, (Fin n → Pt) → ℝ} (hf : RF P.m P.Y K s (2 ^ k * L) (2 ^ k * L) f) (hf' : RF P.m P.Y K s (2 ^ k * L) (2 ^ k * L) fun n l => f n (fl 1 l)) :
    |vl 𝒞 Z C₃ L N X B k f v' - vl 𝒞 Z C₃ L N X B k (fun n l => f n (fl 1 l)) v| ≤ err (Df * (1 + 8 * D) + D' * (1 + 4 * D)) (6 * Df + 3 * Dg + 2 * D') L lam eps k := by
  have hLk := h.L_le k
  have hM1 : 1 ≤ 2 ^ k * L := h.L_one.trans hLk
  have hM0 : 0 < 2 ^ k * L := by linarith
  obtain ⟨p1, p2, p3, p4⟩ := inv_cube_le hM1
  have e0 := h.eps_nn
  have d0 := h.D_nn
  have df0 := h.Df_nn
  have dg0 := h.Dg_nn
  have d'0 := h.D'_nn
  have q0 : 0 ≤ (2 ^ k * L) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hM0.le _
  have q1 : 0 ≤ lam ^ (-(1 / 4) : ℝ) * (2 ^ k * L) ^ (-(1 / 4) : ℝ) := mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.rpow_nonneg hM0.le _)
  rcases lt_or_ge (2 ^ k * L) lam with hk | hk
  · obtain ⟨x, x', hx, hx', h1, h1', h2⟩ := (h.tower k).pair v v' w w' eps (2 * eps) e0 (by linarith) (hv.ts k hk) (hv'.ts k hk) hv.near hv'.near he
    rw [h.lam_eq] at h1 h1' h2
    have b1 := Ed_le (x := lam) d0 hM0 e0 h.G_two
    have b2 := Ed_le (x := lam) (e := 2 * eps) d0 hM0 (by linarith) h.G_two
    have key := h.fb1.step _ hLk _ _ _ _ x x' _ _ _ f hf hf' (h.scell k) (h.half _ hLk) hx hx' (h1.trans b1) (h1'.trans b1) (h2.trans b2)
    refine le_trans key ?_
    unfold err
    generalize 2 ^ k * L = M at *
    have r1 : Df * M * (M ^ (-(3 / 2) : ℝ) + (2 * (2 * eps) + 4 * D / M ^ 3) + (2 * eps + 4 * D / M ^ 3)) = Df * (M * M ^ (-(3 / 2) : ℝ)) + 6 * Df * (M * eps) + 8 * Df * D * (M * (1 / M ^ 3)) := by ring
    rw [r1, p4]
    have r2 : 8 * Df * D * (M * (1 / M ^ 3)) ≤ 8 * Df * D * M ^ (-(1 / 2) : ℝ) := by gcongr
    have r3 : 0 ≤ D' * (1 + 4 * D) * M ^ (-(1 / 2) : ℝ) + (6 * Df + 3 * Dg + 2 * D') * (lam ^ (-(1 / 4) : ℝ) * M ^ (-(1 / 4) : ℝ)) + (3 * Dg + 2 * D') * (M * eps) := by positivity
    nlinarith
  · rw [h.vl_nil hk, h.vl_nil hk]
    have key := h.fb2.step _ hk _ B v v' w w' _ eps (2 * eps) f hf hf' (h.scell' hk hLk) h.eps_one (hv.st _ hk hkt) (hv'.st _ hk hkt) hv.near hv'.near he
    refine le_trans key ?_
    have hsp := rpow_split hlam hk
    unfold err
    generalize 2 ^ k * L = M at *
    have r1 : Dg * M * (M ^ (-(3 / 2) : ℝ) + 2 * eps + eps) = Dg * (M * M ^ (-(3 / 2) : ℝ)) + 3 * Dg * (M * eps) := by ring
    rw [r1, p4]
    have r2 : Dg * M ^ (-(1 / 2) : ℝ) ≤ Dg * (lam ^ (-(1 / 4) : ℝ) * M ^ (-(1 / 4) : ℝ)) := by gcongr
    have r3 : 0 ≤ (Df * (1 + 8 * D) + D' * (1 + 4 * D)) * M ^ (-(1 / 2) : ℝ) + (6 * Df + 2 * Dg + 2 * D') * (lam ^ (-(1 / 4) : ℝ) * M ^ (-(1 / 4) : ℝ)) + (6 * Df + 2 * D') * (M * eps) := by positivity
    nlinarith

/-- Change of the threshold from `2^k L` to `2^{k+1} L`. -/
theorem Env.next (h : Env 𝒞 Z K s C₃ D L Df Dg Dop D' ρ lam t eps N X B) (hlam : 0 < lam) (hv : NearS Em P L ρ lam t eps X B v w) {k : ℕ} (hkt : 2 ^ k * L ≤ t) {f : ∀ n, (Fin n → Pt) → ℝ} (hf : RF P.m P.Y K s (2 ^ (k + 1) * L) 1 f) :
    |vl 𝒞 Z C₃ L N X B k f v - vl 𝒞 Z C₃ L N X B (k + 1) f v| ≤ err (Df * (1 + 8 * D) + D' * (1 + 4 * D)) (6 * Df + 3 * Dg + 2 * D') L lam eps k := by
  have hLk := h.L_le k
  have hM1 : 1 ≤ 2 ^ k * L := h.L_one.trans hLk
  have hM0 : 0 < 2 ^ k * L := by linarith
  obtain ⟨p1, p2, p3, p4⟩ := inv_cube_le hM1
  have e0 := h.eps_nn
  have d0 := h.D_nn
  have df0 := h.Df_nn
  have dg0 := h.Dg_nn
  have d'0 := h.D'_nn
  have h2k : 2 ^ (k + 1) * L = 2 * (2 ^ k * L) := by rw [pow_succ]; ring
  have q0 : 0 ≤ (2 ^ k * L) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hM0.le _
  have q1 : 0 ≤ lam ^ (-(1 / 4) : ℝ) * (2 ^ k * L) ^ (-(1 / 4) : ℝ) := mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.rpow_nonneg hM0.le _)
  have q2 : eps ≤ (2 ^ k * L) * eps := le_mul_of_one_le_left e0 hM1
  rcases lt_or_ge (2 ^ k * L) lam with hk | hk
  · have b1 := Ed_le (x := lam) d0 hM0 e0 h.G_two
    rw [h2k] at hf
    have key := h.thr k v w eps e0 (hv.ts k hk) hv.near (b1.trans (h.half _ hLk)) 1 f hf
    unfold vl
    rw [h2k]
    refine le_trans key ?_
    unfold err
    generalize 2 ^ k * L = M at *
    rw [mul_one]
    have r1 : D' * (M ^ (-(1 / 2) : ℝ) + Ed D M lam eps) ≤ D' * (M ^ (-(1 / 2) : ℝ) + (2 * (M * eps) + 4 * D * M ^ (-(1 / 2) : ℝ))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (b1.trans (add_le_add (by linarith) ?_))) d'0
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left p3 (by linarith)
    refine r1.trans ?_
    have r3 : 0 ≤ Df * (1 + 8 * D) * M ^ (-(1 / 2) : ℝ) + (6 * Df + 3 * Dg + 2 * D') * (lam ^ (-(1 / 4) : ℝ) * M ^ (-(1 / 4) : ℝ)) + (6 * Df + 3 * Dg) * (M * eps) := by positivity
    nlinarith
  · rw [h.vl_nil hk, h.vl_nil (hk.trans (by rw [h2k]; linarith)), abs_sub_comm]
    have key := h.fb2.scale _ hk (2 ^ (k + 1) * L) _ B v 1 eps f (by rw [h2k]; linarith) (by rw [h2k]; exact (h.room _ hLk).dbl) hf (h.scell' hk hLk).1 h.eps_one ⟨w, hv.st _ hk hkt, hv.near⟩
    refine le_trans key ?_
    have hsp := rpow_split hlam hk
    unfold err
    generalize 2 ^ k * L = M at *
    rw [mul_one]
    have r1 : Dg * (1 / M + eps) ≤ Dg * (lam ^ (-(1 / 4) : ℝ) * M ^ (-(1 / 4) : ℝ) + M * eps) := mul_le_mul_of_nonneg_left (add_le_add (p2.trans hsp) q2) dg0
    refine r1.trans ?_
    have r3 : 0 ≤ (Df * (1 + 8 * D) + D' * (1 + 4 * D)) * M ^ (-(1 / 2) : ℝ) + (6 * Df + 2 * Dg + 2 * D') * (lam ^ (-(1 / 4) : ℝ) * M ^ (-(1 / 4) : ℝ)) + (6 * Df + 2 * Dg + 2 * D') * (M * eps) := by positivity
    nlinarith

theorem Env.linear (h : Env 𝒞 Z K s C₃ D L Df Dg Dop D' ρ lam t eps N X B) (k : ℕ) (v : T.Fam Idx.one) {A A' : ℝ} {f g : ∀ n, (Fin n → Pt) → ℝ} (hf : RF P.m P.Y K s (2 ^ k * L) A f) (hg : RF P.m P.Y K s (2 ^ k * L) A' g) :
    vl 𝒞 Z C₃ L N X B k (fun n l => f n l + g n l) v = vl 𝒞 Z C₃ L N X B k f v + vl 𝒞 Z C₃ L N X B k g v ∧ ∀ a : ℝ, vl 𝒞 Z C₃ L N X B k (fun n l => a * f n l) v = a * vl 𝒞 Z C₃ L N X B k f v :=
  h.lin _ (h.L_le k) _ _ _ A A' f g hf hg (h.scell k).1

/-- The functions of the virial estimate at one large time. -/
structure Funs (P : CalcParam) (Z : Cut) (K : ℕ → ℝ) (s L r c₅ C₁ : ℝ) (n : ℕ) : Prop where
  c₅_pos : 0 < c₅
  C₁_nn : 0 ≤ C₁
  K_nn : ∀ N, 0 ≤ K N
  K_one : 1 ≤ K 0
  psi : ∀ k < n, RF P.m P.Y K s (2 ^ k * L) (2 ^ k * L) (psi Z (2 ^ k * L) r) ∧ RF P.m P.Y K s (2 ^ k * L) (2 ^ k * L) fun n l => psi Z (2 ^ k * L) r n (fl 1 l)
  del : ∀ M₁ : ℝ, ∀ k ≤ n, 1 ≤ M₁ → M₁ ≤ 2 ^ k * L → RF P.m P.Y K s M₁ 1 (del Z (2 ^ k * L) r)
  spread : ∀ M : ℝ, 0 < M → M ≤ c₅ * r → RF P.m P.Y K s M 1 (fun _ l => Z.spread (c₅ * r) l)
  kin : RF P.m P.Y K s L 1 (fun _ l => Z.kin L l)
  low : RF P.m P.Y K s L 1 (low Z c₅ C₁ L r) ∧ ∀ n l, Adm P.m P.Y l → 0 ≤ low Z c₅ C₁ L r n l
  top : RF P.m P.Y K s (c₅ * r) 1 (top Z c₅ C₁ (2 ^ n * L) r) ∧ ∀ m l, Adm P.m P.Y l → 0 ≤ top Z c₅ C₁ (2 ^ n * L) r m l

/-- The sum of the values of all `ψ_k`. -/
noncomputable def Asum (𝒞 : Calculus Em P) (Z : Cut) (C₃ L : ℝ) (N : ℕ) (X : ℝ) (B : Reg Idx.one) (r : ℝ) (n : ℕ) (v : T.Fam Idx.one) : ℝ := ∑ k ∈ Finset.range n, vl 𝒞 Z C₃ L N X B k (psi Z (2 ^ k * L) r) v

/-- **One unit of time.** `n₁ ≤ n` is the number with `2^{n₁} L = λ`. -/
theorem one_step {r c₅ C₁ : ℝ} {n n₁ : ℕ} (h : Env 𝒞 Z K s C₃ D L Df Dg Dop D' ρ lam t eps N X B) (hlam : 0 < lam) (hF : Funs P Z K s L r c₅ C₁ n) (hv : NearS Em P L ρ lam t eps X B v w) (hv' : NearS Em P L ρ lam t eps X B v' w') (he : ‖w' - T.evolF Idx.one 1 w‖ ≤ 2 * eps)
    (hn₁ : 2 ^ n₁ * L = lam) (hnn : n₁ ≤ n) (hnr : 2 ^ n * L ≤ r) (hrt : r ≤ t) (hlr : lam ≤ c₅ * r) (hc₅n : c₅ * r ≤ 2 ^ n * L) (hexp : r ≤ Real.exp (lam ^ (1 / 40 : ℝ))) (hLlt : L < lam) :
    2 * vl 𝒞 Z C₃ L N X B 0 (fun _ l => Z.kin L l) v - 2 * C₁ * qf 𝒞 (c₅ * r) B (fun _ l => Z.spread (c₅ * r) l) v -
      ((2 + C₁) * ∑ k ∈ Finset.range n, err (Df * (1 + 8 * D) + D' * (1 + 4 * D)) (6 * Df + 3 * Dg + 2 * D') L lam eps k + 25 * Dop * (C₁ / L) + Df * (L ^ (-(P.δ / 2)) + (2 * eps + 4 * D / L ^ 3)) + C₁ * (Dg * (1 / lam + eps)) +
        Dg * (1 / lam + eps) + Dg * (lam ^ (-(P.δ / 2)) + eps)) ≤ Asum 𝒞 Z C₃ L N X B r n v' - Asum 𝒞 Z C₃ L N X B r n v := by
  set U := Df * (1 + 8 * D) + D' * (1 + 4 * D) with hU
  set H := 6 * Df + 3 * Dg + 2 * D' with hH
  have hL1 := h.L_one
  have hL0 : 0 < L := by linarith
  have mono : ∀ {i j : ℕ}, i ≤ j → (2 : ℝ) ^ i * L ≤ 2 ^ j * L := fun hij => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hij) hL0.le
  have hC₁ := hF.C₁_nn
  have hcr : 0 < c₅ * r := by linarith
  have dg0 := h.Dg_nn
  have e0 := h.eps_nn
  have hLlam : L ≤ lam := by rw [← hn₁]; exact h.L_le n₁
  have two0 : (2 : ℝ) ^ 0 * L = L := by rw [pow_zero, one_mul]
  -- the telescope
  have t1 := telescope (p := fun k => vl 𝒞 Z C₃ L N X B k (psi Z (2 ^ k * L) r) v) (p' := fun k => vl 𝒞 Z C₃ L N X B k (psi Z (2 ^ k * L) r) v')
    (q := fun k => vl 𝒞 Z C₃ L N X B k (fun n l => psi Z (2 ^ k * L) r n (fl 1 l)) v) (e := err U H L lam eps) (d := fun k j => vl 𝒞 Z C₃ L N X B k (del Z (2 ^ j * L) r) v) n
    (fun k hk => by
      have r1 := hF.del (2 ^ k * L) k hk.le (hL1.trans (h.L_le k)) le_rfl
      have r2 := hF.del (2 ^ k * L) (k + 1) hk (hL1.trans (h.L_le k)) (mono (by omega))
      have l1 := (h.linear k v (hF.psi k hk).2 r2).1
      have l2 := (h.linear k v (hF.psi k hk).1 r1).1
      have l3 : (fun n l => psi Z (2 ^ k * L) r n (fl 1 l) + del Z (2 ^ (k + 1) * L) r n l) = fun n l => psi Z (2 ^ k * L) r n l + del Z (2 ^ k * L) r n l := by
        funext n l
        have := psi_fl Z (2 ^ k * L) r n l
        have h2k : 2 ^ (k + 1) * L = 2 * (2 ^ k * L) := by rw [pow_succ]; ring
        rw [h2k]
        linarith
      rw [l3, l2] at l1
      linarith)
    (fun k hk => h.step hlam hv hv' he ((mono hk.le).trans (hnr.trans hrt)) (hF.psi k hk).1 (hF.psi k hk).2)
    (fun k hk => h.next hlam hv ((mono hk.le).trans (hnr.trans hrt)) (hF.del (2 ^ (k + 1) * L) (k + 1) hk (hL1.trans (h.L_le _)) le_rfl))
  have herr : ∀ k, 0 ≤ err U H L lam eps k := fun k => by
    have hM : 0 ≤ 2 ^ k * L := by positivity
    have := h.D_nn; have := h.Df_nn; have := h.D'_nn
    have a1 := Real.rpow_nonneg hM (-(1 / 2) : ℝ)
    have a2 := Real.rpow_nonneg hM (-(1 / 4) : ℝ)
    have a3 := Real.rpow_nonneg hlam.le (-(1 / 4) : ℝ)
    unfold err
    simp only [hU, hH]
    positivity
  -- the lowest scale
  have s1 : RF P.m P.Y K s (2 ^ 0 * L) 1 (del Z (2 ^ 0 * L) r) := hF.del _ 0 (Nat.zero_le _) (by rw [two0]; exact hL1) le_rfl
  have s2 : RF P.m P.Y K s (2 ^ 0 * L) 1 (fun _ l => Z.kin L l) := by rw [two0]; exact hF.kin
  have s3 : RF P.m P.Y K s (2 ^ 0 * L) 1 (fun _ l => Z.spread (c₅ * r) l) := by rw [two0]; exact hF.spread L hL0 (hLlam.trans hlr)
  have s4 : RF P.m P.Y K s (2 ^ 0 * L) |C₁ / L| (fun _ _ => C₁ / L) := RF.const hF.K_nn hF.K_one _
  have m1 := h.linear 0 v (s1.add (s2.smul (-2))) (s3.smul C₁)
  have m2 := h.linear 0 v ((s1.add (s2.smul (-2))).add (s3.smul C₁)) s4
  have m3 := h.linear 0 v s1 (s2.smul (-2))
  have m4 := (h.linear 0 v s2 s2).2 (-2)
  have m5 := (h.linear 0 v s3 s3).2 C₁
  have m6 : vl 𝒞 Z C₃ L N X B 0 (low Z c₅ C₁ L r) v = vl 𝒞 Z C₃ L N X B 0 (del Z (2 ^ 0 * L) r) v + -2 * vl 𝒞 Z C₃ L N X B 0 (fun _ l => Z.kin L l) v + C₁ * vl 𝒞 Z C₃ L N X B 0 (fun _ l => Z.spread (c₅ * r) l) v +
      vl 𝒞 Z C₃ L N X B 0 (fun _ _ => C₁ / L) v := by
    rw [← m4, ← m5, ← m3.1, ← m1.1, ← m2.1]
    congr 1
    funext n l
    simp only [low, two0]
  have m7 : |vl 𝒞 Z C₃ L N X B 0 (fun _ _ => C₁ / L) v| ≤ 25 * Dop * (C₁ / L) := by
    have := h.bound hv (k := 0) (by rw [two0]; linarith [hnr, h.L_le n]) s4
    rwa [abs_of_nonneg (show 0 ≤ C₁ / L by positivity)] at this
  have m8 : -(Df * (L ^ (-(P.δ / 2)) + (2 * eps + 4 * D / L ^ 3))) ≤ vl 𝒞 Z C₃ L N X B 0 (low Z c₅ C₁ L r) v := by
    have b1 := h.fb1.nonneg _ (h.L_le 0) _ _ _ 1 _ (low Z c₅ C₁ L r) (by simpa only [two0] using hF.low.1) hF.low.2 (h.scell 0).1 (h.half _ (h.L_le 0)) (h.near hv (by rw [two0]; exact hLlt))
    have b2 : ∀ M, M = L → -(Df * 1 * (M ^ (-(P.δ / 2)) + (2 * eps + 4 * D / M ^ 3))) = -(Df * (L ^ (-(P.δ / 2)) + (2 * eps + 4 * D / L ^ 3))) := by
      rintro M rfl; rw [mul_one]
    rw [b2 _ two0] at b1
    exact b1
  -- the distances of the points at the time zero of the tower
  have c1 := chain (y := fun k => vl 𝒞 Z C₃ L N X B k (fun _ l => Z.spread (c₅ * r) l) v) (e := err U H L lam eps) n₁ fun k hk =>
    h.next hlam hv ((mono (by omega)).trans (hnr.trans hrt)) (hF.spread _ (by positivity) ((mono (show k + 1 ≤ n₁ by omega)).trans (hn₁.le.trans hlr)))
  have c2 : vl 𝒞 Z C₃ L N X B n₁ (fun _ l => Z.spread (c₅ * r) l) v = qf 𝒞 lam B (fun _ l => Z.spread (c₅ * r) l) v := by rw [h.vl_nil hn₁.ge, hn₁]
  have hcrr : c₅ * r ≤ r := hc₅n.trans hnr
  have c3 := (abs_le.1 (h.fb2.scale lam le_rfl (c₅ * r) _ B v 1 eps _ hlr (hcrr.trans hexp) (hF.spread _ hcr le_rfl) (h.scell' le_rfl hLlam).1 h.eps_one ⟨w, hv.st _ le_rfl (hlr.trans (hcrr.trans hrt)), hv.near⟩)).1
  have c4 : ∑ k ∈ Finset.range n₁, err U H L lam eps k ≤ ∑ k ∈ Finset.range n, err U H L lam eps k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnn) fun k _ _ => herr k
  -- the top
  have hLcr : L ≤ c₅ * r := hLlam.trans hlr
  have hcell := (h.scell' hlr hLcr).1
  have hnear : Near Em P ρ (c₅ * r) eps B v := ⟨w, hv.st _ hlr (hcrr.trans hrt), hv.near⟩
  have hdn := hF.del (2 ^ n * L) n le_rfl (hL1.trans (h.L_le n)) le_rfl
  have hdc := hF.del (c₅ * r) n le_rfl (hL1.trans hLcr) hc₅n
  have d1 : vl 𝒞 Z C₃ L N X B n (del Z (2 ^ n * L) r) v = qf 𝒞 (2 ^ n * L) B (del Z (2 ^ n * L) r) v := h.vl_nil (hlr.trans hc₅n) _ _
  have d2 := (abs_le.1 (h.fb2.scale (c₅ * r) hlr (2 ^ n * L) _ B v 1 eps _ hc₅n (hnr.trans (hexp.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow hlam.le hlr (by norm_num))))) hdn hcell h.eps_one hnear)).2
  have d3 := h.fb2.nonneg (c₅ * r) hlr _ B v 1 eps _ hF.top.1 hF.top.2 hcell h.eps_one hnear
  have d4 := (h.lin (c₅ * r) hLcr _ B v _ _ _ _ ((hF.spread _ hcr le_rfl).smul C₁) (hdc.smul (-1)) hcell).1
  have d5 := (h.lin (c₅ * r) hLcr _ B v _ _ _ _ (hF.spread _ hcr le_rfl) hdc hcell).2 C₁
  have d6 := (h.lin (c₅ * r) hLcr _ B v _ _ _ _ hdc hdc hcell).2 (-1)
  have d7 : qf 𝒞 (c₅ * r) B (top Z c₅ C₁ (2 ^ n * L) r) v = C₁ * qf 𝒞 (c₅ * r) B (fun _ l => Z.spread (c₅ * r) l) v + -1 * qf 𝒞 (c₅ * r) B (del Z (2 ^ n * L) r) v := by
    rw [← d5, ← d6, ← d4]; rfl
  rw [d7] at d3
  have g1 : 1 / (c₅ * r) ≤ 1 / lam := one_div_le_one_div_of_le hlam hlr
  have g2 : (c₅ * r) ^ (-(P.δ / 2)) ≤ lam ^ (-(P.δ / 2)) := Real.rpow_le_rpow_of_nonpos hlam hlr (by linarith [P.δ_pos])
  have g3 : Dg * 1 * (1 / (c₅ * r) + eps) ≤ Dg * (1 / lam + eps) := by rw [mul_one]; gcongr
  have g4 : Dg * 1 * ((c₅ * r) ^ (-(P.δ / 2)) + eps) ≤ Dg * (lam ^ (-(P.δ / 2)) + eps) := by rw [mul_one]; gcongr
  rw [c2] at c1
  have g5 : C₁ * vl 𝒞 Z C₃ L N X B 0 (fun _ l => Z.spread (c₅ * r) l) v ≤ C₁ * (qf 𝒞 (c₅ * r) B (fun _ l => Z.spread (c₅ * r) l) v + Dg * (1 / lam + eps) + ∑ k ∈ Finset.range n, err U H L lam eps k) := by
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    rw [mul_one] at c3
    linarith
  have g6 := (abs_le.1 m7).2
  rw [m6] at m8
  unfold Asum
  exact step_arith t1 m8 g6 g5 (d1.trans_le (by linarith : _ ≤ qf 𝒞 (c₅ * r) B (del Z (2 ^ n * L) r) v + Dg * (1 / lam + eps))) (by linarith)

end

end Virial

end IsingCompleteness
