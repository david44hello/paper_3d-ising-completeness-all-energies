-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsAna

/-!
# Products of symbols are symbols

-/

@[expose] public section

namespace IsingCompleteness.StepsComp
open scoped BigOperators Topology
open Filter Steps

section series
variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The sums of the differences are Lipschitz. -/
theorem sum_lip {V : Set E} (hV : Convex ℝ V) (h : W → E → G) (h' : W → E → E →L[ℝ] G) (hd : ∀ y, ∀ x ∈ V, HasFDerivAt (h y) (h' y x) x) {M : ℝ} (hM : ∀ x ∈ V, ∀ s : Finset W, ∑ y ∈ s, ‖h' y x‖ ≤ M)
    (s : Finset W) {x x' : E} (hx : x ∈ V) (hx' : x' ∈ V) : ∑ y ∈ s, ‖h y x - h y x'‖ ≤ M * ‖x - x'‖ := by
  classical
  let e : (s → G) ≃L[ℝ] PiLp 1 (fun _ : s => G) := (PiLp.continuousLinearEquiv 1 ℝ (fun _ : s => G)).symm
  have hM0 : 0 ≤ M := by simpa using hM x hx ∅
  have hF : ∀ z ∈ V, HasFDerivWithinAt (fun z => e (fun y : s => h y z)) ((e : (s → G) →L[ℝ] PiLp 1 fun _ : s => G).comp (ContinuousLinearMap.pi fun y : s => h' y z)) V z := fun z hz =>
    ((e : (s → G) →L[ℝ] PiLp 1 fun _ : s => G).hasFDerivAt.comp z (hasFDerivAt_pi.2 fun y : s => hd y z hz)).hasFDerivWithinAt
  have hb : ∀ z ∈ V, ‖(e : (s → G) →L[ℝ] PiLp 1 fun _ : s => G).comp (ContinuousLinearMap.pi fun y : s => h' y z)‖ ≤ M := fun z hz => ContinuousLinearMap.opNorm_le_bound _ hM0 fun v => by
    rw [PiLp.norm_eq_of_L1]
    change ∑ y : s, ‖h' y z v‖ ≤ M * ‖v‖
    calc ∑ y : s, ‖h' y z v‖ ≤ ∑ y : s, ‖h' y z‖ * ‖v‖ := Finset.sum_le_sum fun y _ => ContinuousLinearMap.le_opNorm _ _
      _ = (∑ y ∈ s, ‖h' y z‖) * ‖v‖ := by rw [← Finset.sum_mul, Finset.sum_coe_sort s fun y => ‖h' y z‖]
      _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (hM z hz s) (norm_nonneg _)
  have h1 := hV.norm_image_sub_le_of_norm_hasFDerivWithin_le hF hb hx' hx
  rw [PiLp.norm_eq_of_L1] at h1
  rw [← Finset.sum_coe_sort s fun y => ‖h y x - h y x'‖]
  exact h1

variable [CompleteSpace G]

theorem tsum_tail {f : W → G} (hs : Summable fun y => ‖f y‖) (s : Finset W) : ‖∑' y, f y - ∑ y ∈ s, f y‖ ≤ ∑' y, ‖f y‖ - ∑ y ∈ s, ‖f y‖ := by
  classical
  have h1 : Tendsto (fun t : Finset W => ‖∑ y ∈ t, f y - ∑ y ∈ s, f y‖) atTop (𝓝 ‖∑' y, f y - ∑ y ∈ s, f y‖) := (hs.of_norm.hasSum.sub_const _).norm
  have h2 : Tendsto (fun t : Finset W => ∑ y ∈ t, ‖f y‖ - ∑ y ∈ s, ‖f y‖) atTop (𝓝 (∑' y, ‖f y‖ - ∑ y ∈ s, ‖f y‖)) := hs.hasSum.sub_const _
  refine le_of_tendsto_of_tendsto h1 h2 ((eventually_ge_atTop s).mono fun t ht => ?_)
  change ‖∑ y ∈ t, f y - ∑ y ∈ s, f y‖ ≤ ∑ y ∈ t, ‖f y‖ - ∑ y ∈ s, ‖f y‖
  rw [← Finset.sum_sdiff ht, add_sub_cancel_right, ← Finset.sum_sdiff (f := fun y => ‖f y‖) ht, add_sub_cancel_right]
  exact norm_sum_le _ _

/-- Bounded sums of the norms of the functions and of their derivatives give locally uniform convergence. -/
theorem sum_conv {U : Set E} (hU : IsOpen U) (h : W → E → G) (h' : W → E → E →L[ℝ] G) (hd : ∀ y, ∀ x ∈ U, HasFDerivAt (h y) (h' y x) x) {M M' : ℝ} (hM : ∀ x ∈ U, ∀ s : Finset W, ∑ y ∈ s, ‖h y x‖ ≤ M)
    (hM' : ∀ x ∈ U, ∀ s : Finset W, ∑ y ∈ s, ‖h' y x‖ ≤ M') : TendstoLocallyUniformlyOn (fun (s : Finset W) x => ∑ y ∈ s, h y x) (fun x => ∑' y, h y x) atTop U := by
  have hs : ∀ x ∈ U, Summable fun y => ‖h y x‖ := fun x hx => summable_of_sum_le (fun _ => norm_nonneg _) (hM x hx)
  have hcont : ContinuousOn (fun x => ∑' y, ‖h y x‖) U := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
    refine (continuousAt_of_locally_lipschitz hr M' fun z hz => ?_).continuousWithinAt
    have hz' : z ∈ Metric.ball x r := hz
    have a1 : Tendsto (fun s : Finset W => ∑ y ∈ s, ‖h y z‖) atTop (𝓝 (∑' y, ‖h y z‖)) := (hs z (hball hz')).hasSum
    have a2 : Tendsto (fun s : Finset W => ∑ y ∈ s, ‖h y x‖) atTop (𝓝 (∑' y, ‖h y x‖)) := (hs x hx).hasSum
    have h1 : Tendsto (fun s : Finset W => |∑ y ∈ s, ‖h y z‖ - ∑ y ∈ s, ‖h y x‖|) atTop (𝓝 |∑' y, ‖h y z‖ - ∑' y, ‖h y x‖|) := (a1.sub a2).abs
    rw [Real.dist_eq, dist_eq_norm]
    refine le_of_tendsto' h1 fun s => ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => abs_norm_sub_norm_le _ _).trans ?_)
    exact sum_lip (convex_ball x r) h h' (fun y z hz => hd y z (hball hz)) (fun z hz => hM' z (hball hz)) s hz' (Metric.mem_ball_self hr)
  have hdini : TendstoLocallyUniformlyOn (fun (s : Finset W) x => ∑ y ∈ s, ‖h y x‖) (fun x => ∑' y, ‖h y x‖) atTop U :=
    Monotone.tendstoLocallyUniformlyOn_of_forall_tendsto (fun s => continuousOn_finsetSum _ fun y _ x hx => ((hd y x hx).continuousAt.continuousWithinAt).norm)
      (fun x _ s t hst => Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => norm_nonneg _) hcont fun x hx => (hs x hx).hasSum
  rw [Metric.tendstoLocallyUniformlyOn_iff] at hdini ⊢
  intro ε hε x hx
  obtain ⟨t, ht, h1⟩ := hdini ε hε x hx
  refine ⟨t ∩ U, inter_mem ht self_mem_nhdsWithin, h1.mono fun s h2 z hz => ?_⟩
  have h3 := h2 z hz.1
  rw [Real.dist_eq] at h3
  rw [dist_eq_norm]
  exact ((tsum_tail (hs z hz.2) s).trans (le_abs_self _)).trans_lt h3

/-- One step: the derivative of the sum of a series, with the derivatives given through an isometry. -/
theorem tsum_deriv {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [CompleteSpace G₂] {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] {U : Set E} (hU : IsOpen U) (iso : G₂ ≃ₗᵢ[ℝ] (E →L[ℝ] G₁)) (f : W → E → G₁)
    (d : W → E → G₂) (d' : W → E → E →L[ℝ] G₂) (hf : ∀ y, ∀ x ∈ U, HasFDerivAt (f y) (iso (d y x)) x) (hd : ∀ y, ∀ x ∈ U, HasFDerivAt (d y) (d' y x) x) {M M' : ℝ} (hM : ∀ x ∈ U, ∀ s : Finset W, ∑ y ∈ s, ‖d y x‖ ≤ M)
    (hM' : ∀ x ∈ U, ∀ s : Finset W, ∑ y ∈ s, ‖d' y x‖ ≤ M') (F : E → G₁) (hF : ∀ x ∈ U, HasSum (fun y => f y x) (F x)) {x : E} (hx : x ∈ U) : HasFDerivAt F (iso (∑' y, d y x)) x := by
  have h1 := sum_conv hU d d' hd hM hM'
  have h2 : TendstoLocallyUniformlyOn (fun (s : Finset W) x => iso (∑ y ∈ s, d y x)) (fun x => iso (∑' y, d y x)) atTop U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at h1 ⊢
    intro ε hε x hx
    obtain ⟨t, ht, h3⟩ := h1 ε hε x hx
    exact ⟨t, ht, h3.mono fun s h4 z hz => by rw [iso.dist_map]; exact h4 z hz⟩
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn (f := fun (s : Finset W) x => ∑ y ∈ s, f y x) hU h2 (fun s z hz => ?_) (fun z hz => hF z hz) hx
  rw [map_sum]
  exact HasFDerivAt.fun_sum fun y _ => hf y z hz

/-- **Series of smooth functions** with bounded sums of the derivatives. -/
theorem smooth_tsum {U : Set E} (hU : IsOpen U) (g : W → E → G) (hg : ∀ y, ContDiffOn ℝ (⊤ : ℕ∞) (g y) U) (M : ℕ → ℝ) (hM : ∀ k, ∀ x ∈ U, ∀ s : Finset W, ∑ y ∈ s, ‖iteratedFDeriv ℝ k (g y) x‖ ≤ M k) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑' y, g y x) U ∧ ∀ k, ∀ x ∈ U, iteratedFDeriv ℝ k (fun x => ∑' y, g y x) x = ∑' y, iteratedFDeriv ℝ k (g y) x := by
  have hd : ∀ (k : ℕ) y, ∀ z ∈ U, HasFDerivAt (iteratedFDeriv ℝ k (g y)) (fderiv ℝ (iteratedFDeriv ℝ k (g y)) z) z := fun k y z hz =>
    (((hg y).contDiffAt (hU.mem_nhds hz)).differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top k))).hasFDerivAt
  have hs : ∀ k, ∀ x ∈ U, Summable fun y => iteratedFDeriv ℝ k (g y) x := fun k x hx => (summable_of_sum_le (fun _ => norm_nonneg _) (hM k x hx)).of_norm
  have step : ∀ k : ℕ, (∀ x ∈ U, iteratedFDeriv ℝ k (fun x => ∑' y, g y x) x = ∑' y, iteratedFDeriv ℝ k (g y) x) →
      ∀ x ∈ U, HasFDerivAt (iteratedFDeriv ℝ k (fun x => ∑' y, g y x)) (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) G (∑' y, iteratedFDeriv ℝ (k + 1) (g y) x)) x := by
    intro k hk x hx
    refine tsum_deriv hU (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) G) (fun y => iteratedFDeriv ℝ k (g y)) (fun y => iteratedFDeriv ℝ (k + 1) (g y)) (fun y z => fderiv ℝ (iteratedFDeriv ℝ (k + 1) (g y)) z)
      (fun y z hz => ?_) (hd (k + 1)) (hM (k + 1)) (M' := M (k + 2)) (fun z hz s => ?_) _ (fun z hz => ?_) hx
    · have h1 := hd k y z hz
      rw [fderiv_iteratedFDeriv] at h1
      exact h1
    · simp only [norm_fderiv_iteratedFDeriv]; exact hM (k + 2) z hz s
    · rw [hk z hz]; exact (hs k z hz).hasSum
  have main : ∀ k : ℕ, ∀ x ∈ U, iteratedFDeriv ℝ k (fun x => ∑' y, g y x) x = ∑' y, iteratedFDeriv ℝ k (g y) x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv.map_tsum
    | succ k ih =>
      intro x hx
      have h1 := (step k ih x hx).fderiv
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h1, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨contDiffOn_of_differentiableOn fun m _ x hx => ?_, main⟩
  exact ((step m (main m) x hx).differentiableAt.differentiableWithinAt).congr (fun z hz => iteratedFDerivWithin_of_isOpen m hU hz) (iteratedFDerivWithin_of_isOpen m hU hx)

end series

theorem room_open (m Y r : ℝ) (n : ℕ) : IsOpen {l : Fin n → Pt | Room m Y r l} := isOpen_room r

/-! ### Positions in units of the scale -/

/-- Positions in units of the scale. -/
noncomputable def sc (L : ℝ) {n : ℕ} (u : Fin n → Pt) : Fin n → Pt := fun c => ((u c).1, (u c).2.1, L • (u c).2.2)

theorem movePts_sc (L : ℝ) {n : ℕ} (u v : Fin n → Pt) : movePts L (sc L u) v = sc L (u + v) := by
  funext c
  simp only [movePts, sc, Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add]

theorem sc_sc (a b : ℝ) {n : ℕ} (l : Fin n → Pt) : sc a (sc b l) = sc (a * b) l := by
  funext c; simp only [sc, smul_smul]

theorem sc_one {n : ℕ} (l : Fin n → Pt) : sc 1 l = l := by
  funext c; simp only [sc, one_smul]

theorem sc_inv {L : ℝ} (hL : 0 < L) {n : ℕ} (l : Fin n → Pt) : sc L (sc L⁻¹ l) = l := by rw [sc_sc, mul_inv_cancel₀ hL.ne', sc_one]

theorem sc_inv' {L : ℝ} (hL : 0 < L) {n : ℕ} (l : Fin n → Pt) : sc L⁻¹ (sc L l) = l := by rw [sc_sc, inv_mul_cancel₀ hL.ne', sc_one]

theorem contDiff_sc (L : ℝ) (n : ℕ) {k : ℕ∞} : ContDiff ℝ k (sc L : (Fin n → Pt) → Fin n → Pt) := by
  unfold sc; fun_prop

theorem symDeriv_sc {L : ℝ} (hL : 0 < L) (N : ℕ) {n : ℕ} (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : symDeriv L N F l = ‖iteratedFDeriv ℝ N (fun u => F (sc L u)) (sc L⁻¹ l)‖ := by
  unfold symDeriv
  have h : (fun u => F (movePts L l u)) = fun u => (fun u => F (sc L u)) (sc L⁻¹ l + u) := by
    funext u
    conv_lhs => rw [← sc_inv hL l]
    rw [movePts_sc]
  rw [h]
  have h2 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun u => F (sc L u)) N (sc L⁻¹ l) 0
  rw [add_zero] at h2
  exact congrArg norm h2

theorem symDeriv_zero' (L : ℝ) {n : ℕ} (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : symDeriv L 0 F l = ‖F l‖ := by
  unfold symDeriv
  rw [norm_iteratedFDeriv_zero]
  congr 2
  funext c; simp [movePts]

/-! ### The product -/

theorem sigma_bound {Y : Type} {α : Y → Type} [∀ y, Fintype (α y)] {h : (Σ y, α y) → ℝ} (h0 : ∀ p, 0 ≤ h p) {M : ℝ} (hM : ∀ s : Finset Y, ∑ y ∈ s, ∑ a, h ⟨y, a⟩ ≤ M) (s : Finset (Σ y, α y)) : ∑ p ∈ s, h p ≤ M := by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := (s.image Sigma.fst).sigma fun _ => Finset.univ) (fun p hp => Finset.mem_sigma.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩) fun p _ _ => h0 p).trans ?_
  rw [Finset.sum_sigma]; exact hM _

/-- The constants of a product. -/
noncomputable def compK (K : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (K i * K (N - i))

theorem compK_nonneg {K : ℕ → ℝ} {A A' : ℝ} (h : ∀ i, 0 ≤ K i * A) (hA : 0 ≤ A) (hA' : 0 ≤ A') (N : ℕ) : 0 ≤ compK K N * (A * A') := by
  rcases hA.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have hK : ∀ i, 0 ≤ K i := fun i => nonneg_of_mul_nonneg_left (h i) h0
    exact mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hK _) (hK _))) (mul_nonneg hA hA')

section comp
variable {P : CalcParam} {K : ℕ → ℝ} {L A A' : ℝ} {I J J' : Idx} {Ψ : Sym I J} {Φ : Sym J J'}

/-- One term of the product: the component and the labels in between. -/
noncomputable def term (Φ : Sym J J') (Ψ : Sym I J) (w : I.W) (z : J'.W) {n : ℕ} (o : Fin n → I.ι w) (t : Fin n → J'.ι z) (p : Σ y : J.W, (Fin n → J.ι y)) (l : Fin n → Pt) : ℂ := Φ p.1 z n p.2 t l * Ψ w p.1 n o p.2 l

variable (hΨ : IsSym P K L A Ψ) (hΦ : IsSym P K L A' Φ)
include hΨ hΦ

theorem term_smooth (w : I.W) (z : J'.W) {n : ℕ} (o : Fin n → I.ι w) (t : Fin n → J'.ι z) (p : Σ y : J.W, (Fin n → J.ι y)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => term Φ Ψ w z o t p (sc L u)) {u | Room P.m P.Y (1 / 6) u} :=
  ((hΦ.smooth p.1 z n p.2 t).comp (contDiff_sc L n).contDiffOn fun _ hu => hu).mul ((hΨ.smooth w p.1 n o p.2).comp (contDiff_sc L n).contDiffOn fun _ hu => hu)

theorem term_deriv (w : I.W) (z : J'.W) {n : ℕ} (o : Fin n → I.ι w) (t : Fin n → J'.ι z) (p : Σ y : J.W, (Fin n → J.ι y)) {l : Fin n → Pt} (hl : Room P.m P.Y (1 / 6) l) (N : ℕ) :
    symDeriv L N (term Φ Ψ w z o t p) l ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (symDeriv L i (Φ p.1 z n p.2 t) l * symDeriv L (N - i) (Ψ w p.1 n o p.2) l) := by
  have hL := hΨ.scale_pos
  simp only [symDeriv_sc hL]
  have hU : IsOpen {u : Fin n → Pt | Room P.m P.Y (1 / 6) u} := room_open _ _ _ _
  have hx : sc L⁻¹ l ∈ {u : Fin n → Pt | Room P.m P.Y (1 / 6) u} := hl
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Φ p.1 z n p.2 t (sc L u)) {u | Room P.m P.Y (1 / 6) u} := (hΦ.smooth p.1 z n p.2 t).comp (contDiff_sc L n).contDiffOn fun _ hu => hu
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Ψ w p.1 n o p.2 (sc L u)) {u | Room P.m P.Y (1 / 6) u} := (hΨ.smooth w p.1 n o p.2).comp (contDiff_sc L n).contDiffOn fun _ hu => hu
  have h3 := norm_iteratedFDerivWithin_mul_le h1 h2 hU.uniqueDiffOn hx (n := N) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen N hU hx] at h3
  refine h3.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (N - i) hU hx, mul_assoc]

theorem row_term (w : I.W) {n : ℕ} (o : Fin n → I.ι w) {l : Fin n → Pt} (hl : Room P.m P.Y (1 / 6) l) (N : ℕ) (s : Finset J'.W) (S : Finset (Σ y : J.W, (Fin n → J.ι y))) :
    ∑ p ∈ S, ∑ z ∈ s, ∑ t, symDeriv L N (term Φ Ψ w z o t p) l ≤ compK K N * (A * A') * L ^ (P.δ * N) := by
  have hL := hΨ.scale_pos
  have hs0 : ∀ i {n : ℕ} (F : (Fin n → Pt) → ℂ) l, 0 ≤ symDeriv L i F l := fun i n F l => norm_nonneg _
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, -⟩
  · rw [Finset.sum_empty]
    refine mul_nonneg (compK_nonneg (fun i => ?_) hΨ.amp hΦ.amp N) (Real.rpow_nonneg hL.le _)
    have h1 : 0 ≤ K i * A * L ^ (P.δ * i) := by simpa using hΨ.row i w n o l hl ∅
    exact nonneg_of_mul_nonneg_left h1 (Real.rpow_pos_of_pos hL _)
  have hK0 : ∀ i : ℕ, 0 ≤ K i * A' * L ^ (P.δ * i) := fun i => by simpa using hΦ.row i p₀.1 n p₀.2 l hl ∅
  have h1 : ∀ p : Σ y : J.W, (Fin n → J.ι y), ∑ z ∈ s, ∑ t, symDeriv L N (term Φ Ψ w z o t p) l ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ((K i * A' * L ^ (P.δ * i)) * symDeriv L (N - i) (Ψ w p.1 n o p.2) l) := by
    intro p
    calc ∑ z ∈ s, ∑ t, symDeriv L N (term Φ Ψ w z o t p) l
        ≤ ∑ z ∈ s, ∑ t, ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (symDeriv L i (Φ p.1 z n p.2 t) l * symDeriv L (N - i) (Ψ w p.1 n o p.2) l) :=
          Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => term_deriv hΨ hΦ w z o t p hl N
      _ = ∑ z ∈ s, ∑ i ∈ Finset.range (N + 1), ∑ t, (N.choose i : ℝ) * (symDeriv L i (Φ p.1 z n p.2 t) l * symDeriv L (N - i) (Ψ w p.1 n o p.2) l) := Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ i ∈ Finset.range (N + 1), ∑ z ∈ s, ∑ t, (N.choose i : ℝ) * (symDeriv L i (Φ p.1 z n p.2 t) l * symDeriv L (N - i) (Ψ w p.1 n o p.2) l) := Finset.sum_comm
      _ = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ((∑ z ∈ s, ∑ t, symDeriv L i (Φ p.1 z n p.2 t) l) * symDeriv L (N - i) (Ψ w p.1 n o p.2) l) := by simp only [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hΦ.row i p.1 n p.2 l hl s) (hs0 _ _ _)) (Nat.cast_nonneg _)
  calc ∑ p ∈ S, ∑ z ∈ s, ∑ t, symDeriv L N (term Φ Ψ w z o t p) l
      ≤ ∑ p ∈ S, ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ((K i * A' * L ^ (P.δ * i)) * symDeriv L (N - i) (Ψ w p.1 n o p.2) l) := Finset.sum_le_sum fun p _ => h1 p
    _ = ∑ i ∈ Finset.range (N + 1), ∑ p ∈ S, (N.choose i : ℝ) * ((K i * A' * L ^ (P.δ * i)) * symDeriv L (N - i) (Ψ w p.1 n o p.2) l) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ((K i * A' * L ^ (P.δ * i)) * ∑ p ∈ S, symDeriv L (N - i) (Ψ w p.1 n o p.2) l) := by simp only [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ((K i * A' * L ^ (P.δ * i)) * (K (N - i) * A * L ^ (P.δ * (N - i : ℕ)))) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sigma_bound (h := fun p : Σ y : J.W, (Fin n → J.ι y) => symDeriv L (N - i) (Ψ w p.1 n o p.2) l) (fun _ => hs0 _ _ _) (hΨ.row (N - i) w n o l hl) S) (hK0 i)) (Nat.cast_nonneg _)
    _ = _ := by
        unfold compK
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h2 : L ^ (P.δ * N) = L ^ (P.δ * i) * L ^ (P.δ * (N - i : ℕ)) := by rw [← Real.rpow_add hL, Nat.cast_sub hi']; congr 1; ring
        rw [h2]; ring

/-- The product at one configuration is the sum over the components and the labels in between. -/
theorem comp_sum (w : I.W) (z : J'.W) {n : ℕ} (o : Fin n → I.ι w) (t : Fin n → J'.ι z) {l : Fin n → Pt} (hl : Room P.m P.Y (1 / 6) l) :
    (∀ N, Summable fun p => symDeriv L N (term Φ Ψ w z o t p) l) ∧ Φ.comp Ψ w z n o t l = ∑' p, term Φ Ψ w z o t p l := by
  have hs : ∀ N, Summable fun p => symDeriv L N (term Φ Ψ w z o t p) l := fun N => summable_of_sum_le (fun _ => norm_nonneg _) fun S => by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (row_term hΨ hΦ w o hl N {z} S)
    rw [Finset.sum_singleton]
    exact Finset.single_le_sum (f := fun t => symDeriv L N (term Φ Ψ w z o t p) l) (fun _ _ => norm_nonneg _) (Finset.mem_univ t)
  refine ⟨hs, ?_⟩
  have h0 : Summable fun p => term Φ Ψ w z o t p l := by
    refine Summable.of_norm ((hs 0).congr fun p => ?_)
    rw [symDeriv_zero']
  rw [h0.tsum_sigma]
  unfold Sym.comp
  exact tsum_congr fun y => (tsum_fintype _).symm

theorem comp_smooth (w : I.W) (z : J'.W) {n : ℕ} (o : Fin n → I.ι w) (t : Fin n → J'.ι z) : ContDiffOn ℝ (⊤ : ℕ∞) (Φ.comp Ψ w z n o t) {l | Room P.m P.Y (1 / 6) l} ∧
    ∀ N l, Room P.m P.Y (1 / 6) l → symDeriv L N (Φ.comp Ψ w z n o t) l ≤ ∑' p, symDeriv L N (term Φ Ψ w z o t p) l := by
  have hL := hΨ.scale_pos
  have hU : IsOpen {u : Fin n → Pt | Room P.m P.Y (1 / 6) u} := room_open _ _ _ _
  have hd : ∀ (N : ℕ) (p : Σ y : J.W, (Fin n → J.ι y)) (u : Fin n → Pt), ‖iteratedFDeriv ℝ N (fun u => term Φ Ψ w z o t p (sc L u)) u‖ = symDeriv L N (term Φ Ψ w z o t p) (sc L u) := fun N p u => by
    rw [symDeriv_sc hL, sc_inv' hL]
  obtain ⟨h1, h2⟩ := smooth_tsum hU (fun p u => term Φ Ψ w z o t p (sc L u)) (fun p => term_smooth hΨ hΦ w z o t p) (fun N => compK K N * (A * A') * L ^ (P.δ * N)) fun N u hu S => by
    have hu' : Room P.m P.Y (1 / 6) (sc L u) := hu
    simp only [hd]
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (row_term hΨ hΦ w o hu' N {z} S)
    rw [Finset.sum_singleton]
    exact Finset.single_le_sum (f := fun t => symDeriv L N (term Φ Ψ w z o t p) (sc L u)) (fun _ _ => norm_nonneg _) (Finset.mem_univ t)
  have he : ∀ u ∈ {u : Fin n → Pt | Room P.m P.Y (1 / 6) u}, Φ.comp Ψ w z n o t (sc L u) = ∑' p, term Φ Ψ w z o t p (sc L u) := fun u hu => (comp_sum hΨ hΦ w z o t (show Room P.m P.Y (1 / 6) (sc L u) from hu)).2
  constructor
  · refine (h1.comp (contDiff_sc L⁻¹ n).contDiffOn fun _ hl => hl).congr fun l hl => ?_
    have h3 := he (sc L⁻¹ l) hl
    rw [sc_inv hL] at h3
    simp only [Function.comp_apply, sc_inv hL]
    exact h3
  · intro N l hl
    have hl' : sc L⁻¹ l ∈ {u : Fin n → Pt | Room P.m P.Y (1 / 6) u} := hl
    have h3 : (fun u => Φ.comp Ψ w z n o t (sc L u)) =ᶠ[𝓝 (sc L⁻¹ l)] fun u => ∑' p, term Φ Ψ w z o t p (sc L u) := eventually_of_mem (hU.mem_nhds hl') he
    have h4 : ∀ p, ‖iteratedFDeriv ℝ N (fun u => term Φ Ψ w z o t p (sc L u)) (sc L⁻¹ l)‖ = symDeriv L N (term Φ Ψ w z o t p) l := fun p => by rw [hd, sc_inv hL]
    rw [symDeriv_sc hL, (h3.iteratedFDeriv ℝ N).eq_of_nhds, h2 N _ hl']
    refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr h4)
    exact ((comp_sum hΨ hΦ w z o t hl).1 N).congr fun p => (h4 p).symm

theorem comp_row (N : ℕ) (w : I.W) (n : ℕ) (o : Fin n → I.ι w) (l : Fin n → Pt) (hl : Room P.m P.Y (1 / 6) l) (s : Finset J'.W) :
    ∑ z ∈ s, ∑ t, symDeriv L N (Φ.comp Ψ w z n o t) l ≤ compK K N * (A * A') * L ^ (P.δ * N) := by
  refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => (comp_smooth hΨ hΦ w z o t).2 N l hl).trans ?_
  exact hasSum_le_of_sum_le (hasSum_sum fun z _ => hasSum_sum fun t _ => ((comp_sum hΨ hΦ w z o t hl).1 N).hasSum) (row_term hΨ hΦ w o hl N s)

omit hΨ hΦ in
theorem comp_adj (Φ : Sym J J') (Ψ : Sym I J) : (Φ.comp Ψ).adj = Ψ.adj.comp Φ.adj := by
  funext z w n t o l
  change star (∑' y : J.W, ∑ a : Fin n → J.ι y, Φ y z n a t l * Ψ w y n o a l) = ∑' y : J.W, ∑ a : Fin n → J.ι y, star (Ψ w y n o a l) * star (Φ y z n a t l)
  rw [tsum_star]
  refine tsum_congr fun y => ?_
  rw [star_sum]
  exact Finset.sum_congr rfl fun a _ => star_mul _ _

/-- A nonzero value of the product has labels in between at which both factors do not vanish. -/
theorem comp_ne {w : I.W} {z : J'.W} {n : ℕ} {o : Fin n → I.ι w} {t : Fin n → J'.ι z} {l : Fin n → Pt} (h : Φ.comp Ψ w z n o t l ≠ 0) : ∃ (y : J.W) (a : Fin n → J.ι y), Φ y z n a t l ≠ 0 ∧ Ψ w y n o a l ≠ 0 := by
  by_contra hne
  push Not at hne
  refine h ?_
  unfold Sym.comp
  refine (tsum_congr fun y => Finset.sum_eq_zero fun a _ => ?_).trans tsum_zero
  by_cases h1 : Φ y z n a t l = 0
  · rw [h1, zero_mul]
  · rw [hne y a h1, mul_zero]

/-- **Products of symbols are symbols.** -/
theorem isSym_comp : IsSym P (compK K) L (A * A') (Φ.comp Ψ) where
  scale_pos := hΨ.scale_pos
  amp := mul_nonneg hΨ.amp hΦ.amp
  perm w z n π o t l := by
    unfold Sym.comp
    refine tsum_congr fun y => ?_
    refine (Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl (J.ι y))) fun a => Φ y z n a (t ∘ π) (l ∘ π) * Ψ w y n (o ∘ π) a (l ∘ π)).symm.trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (Equiv.arrowCongr π.symm (Equiv.refl (J.ι y))) a = a ∘ π := rfl
    rw [e, hΦ.perm, hΨ.perm]
  smooth w z n o t := (comp_smooth hΨ hΦ w z o t).1
  row := comp_row hΨ hΦ
  col N z n t l hl s := by
    have h1 := comp_row (isSym_adj hΦ) (isSym_adj hΨ) N z n t l hl s
    rw [← comp_adj, mul_comm A' A] at h1
    refine le_trans (le_of_eq ?_) h1
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun o _ => (symDeriv_star L N _ l).symm
  merge w z n n' π o t l l' hπ hm hl hd := by
    unfold Sym.comp
    refine tsum_congr fun y => (Fintype.sum_of_injective (fun a : Fin n' → J.ι y => a ∘ π) hπ.injective_comp_right _ _ (fun a ha => ?_) fun a => ?_).symm
    · by_contra hne
      have h1 : Φ y z n a (t ∘ π) l ≠ 0 := fun h => hne (by rw [h, zero_mul])
      have h2 : Ψ w y n (o ∘ π) a l ≠ 0 := fun h => hne (by rw [h, mul_zero])
      refine ha ⟨a ∘ Function.surjInv hπ, ?_⟩
      funext c
      by_contra hac
      have h3 : π (Function.surjInv hπ (π c)) = π c := Function.surjInv_eq hπ _
      have h4 := hΨ.sep w y n (o ∘ π) a l hl h2 (Function.surjInv hπ (π c)) c (fun h => hac (h.1 (congrArg o h3)))
      have h5 := hd _ _ h3
      have h6 := mul_pos P.ε₀_pos hΨ.scale_pos
      have h7 := mul_le_mul_of_nonneg_right P.ε₀_small hΨ.scale_pos.le
      linarith
    · change Φ y z n' a t l' * Ψ w y n' o a l' = Φ y z n (a ∘ π) (t ∘ π) l * Ψ w y n (o ∘ π) (a ∘ π) l
      rw [hΦ.merge y z n n' π a t l l' hπ hm hl hd, hΨ.merge w y n n' π o a l l' hπ hm hl hd]
  occupied w z n o t l h := by
    obtain ⟨y, a, h1, h2⟩ := comp_ne hΨ hΦ h
    exact ⟨(hΨ.occupied _ _ _ _ _ _ h2).1, (hΦ.occupied _ _ _ _ _ _ h1).2⟩
  sep w z n o t l hl h c c' hc := by
    obtain ⟨y, a, h1, h2⟩ := comp_ne hΨ hΦ h
    by_cases h3 : o c = o c' ↔ a c = a c'
    · exact hΦ.sep _ _ _ _ _ _ hl h1 c c' fun h4 => hc (h3.trans h4)
    · exact hΨ.sep _ _ _ _ _ _ hl h2 c c' h3

end comp

end IsingCompleteness.StepsComp
