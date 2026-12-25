-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialUnit

/-!
# Symbols that rename the factors

If the symbol is one for the new factors `β ∘ (old factors)` and zero otherwise, the operator for one cutting is the product map of `β` applied to the operator of the symbol one: both have the same parts, read in the new and in the old factors.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Numbers -/

/-- Exponentially small numbers beat powers, the numbers of cells and constants. -/
lemma asyC (a b M N Kc : ℝ) {c ρ ε : ℝ} (hc : 0 < c) (hρ : 1 / 40 < ρ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, Kc * (L ^ M * Real.exp (a * L ^ (1 / 40 : ℝ) + b * L ^ (1 / 100 : ℝ)) * Real.exp (-(c * L ^ ρ))) ≤ ε * L ^ (-N) := by
  filter_upwards [asy a b (M + N + 1) hc hρ, eventually_ge_atTop (|Kc| / ε), eventually_gt_atTop 0] with L h1 h2 h3
  set E := Real.exp (a * L ^ (1 / 40 : ℝ) + b * L ^ (1 / 100 : ℝ)) * Real.exp (-(c * L ^ ρ)) with hE
  have hE0 : 0 < E := by positivity
  rw [Real.rpow_add h3, Real.rpow_add h3, Real.rpow_one, mul_assoc] at h1
  have hM := Real.rpow_pos_of_pos h3 M
  have hN := Real.rpow_pos_of_pos h3 N
  rw [div_le_iff₀ hε] at h2
  rw [Real.rpow_neg h3.le, mul_assoc (L ^ M), ← div_eq_mul_inv, le_div_iff₀ hN]
  calc Kc * (L ^ M * E) * L ^ N ≤ |Kc| * (L ^ M * E) * L ^ N := by gcongr; exact le_abs_self _
    _ ≤ (L * ε) * (L ^ M * E) * L ^ N := by gcongr
    _ = ε * (L ^ M * L ^ N * L * E) := by ring
    _ ≤ ε * 1 := by gcongr
    _ = ε := mul_one _

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-! ### Quantized functions keep vectors occupied -/

lemma pvac_expo (z : Plane) (L : ℝ) (a : Vec3 × (ℝ × ℝ)) (v : T.H) : pvac T (T.expo z L a v) = T.expo z L a (pvac T v) := by
  let U : T.H →ₗᵢ[ℂ] T.H := ⟨(T.expo z L a).toLinearMap, T.expo_norm z L a⟩
  have h : ⟪T.vac, T.expo z L a v⟫_ℂ = ⟪T.vac, v⟫_ℂ := by
    conv_lhs => rw [← T.expo_vac z L a]
    exact U.inner_map_map T.vac v
  rw [pvac_apply, pvac_apply, map_smul, T.expo_vac, h]

lemma occ_expoN {ν : Type} [Fintype ν] (z : ν → Plane) (L : ℝ) (a : ν → Vec3 × (ℝ × ℝ)) (x : T.HH ν) : T.occ (T.expoN z L a x) = T.expoN z L a (T.occ x) := by
  have h : (T.occ (ι := ν)).comp (T.expoN z L a) = (T.expoN z L a).comp T.occ := by
    unfold ScalingLimit.occ ScalingLimit.expoN
    rw [HT.map_comp, HT.map_comp]
    congr 1; funext i; ext v
    change T.expo (z i) L (a i) v - pvac T (T.expo (z i) L (a i) v) = T.expo (z i) L (a i) (v - pvac T v)
    rw [pvac_expo, map_sub]
  exact congrArg (fun A => A x) h

lemma quant_occ {ν : Type} [Fintype ν] (z : ν → Plane) (L : ℝ) (F : (ν → Pt) → ℂ) {x : T.HH ν} (hx : T.Occupied x) : T.Occupied (T.quant z L F x) := by
  classical
  unfold ScalingLimit.quant
  split_ifs with h
  · change T.occ _ = _
    rw [h.choose_spec x]
    by_cases hi : Integrable fun a => hatF F a • T.expoN z L a x
    · rw [← ContinuousLinearMap.integral_comp_comm _ hi]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      beta_reduce
      rw [map_smul, occ_expoN, hx]
    · rw [integral_undef hi, map_zero]
  · change T.occ 0 = 0
    rw [map_zero]

/-! ### The cutoff block -/

lemma room_mono {m Y r r' : ℝ} (hm : 0 < m) (hY : 0 < Y) (hr : r < 1) (hrr : r ≤ r') {n : ℕ} {l : Fin n → Pt} (h : Room m Y r l) : Room m Y r' l := by
  refine ⟨fun c => ⟨?_, ?_⟩, h.2.trans_le ?_⟩
  · have := (h.1 c).1; nlinarith
  · have h1 := h.1 c
    have h2 : 0 < (l c).1 := lt_trans (mul_pos (by linarith) hm) h1.1
    nlinarith
  · nlinarith

/-- The cutoffs of a block. -/
noncomputable def cutB (𝒟 : OpData P) (n : ℕ) (l : Fin n → Pt) : ℂ := ((𝒟.χ n l * ∏ i, 𝒟.ρ (l i) : ℝ) : ℂ)

lemma blk_eq (𝒟 : OpData P) (L : ℝ) {n : ℕ} (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : 𝒟.blk L z F l = cutB 𝒟 n l * F fun i => ptAt (z i) L (l i) := rfl

lemma cutB_supp (𝒟 : OpData P) {n : ℕ} {l : Fin n → Pt} (h : cutB 𝒟 n l ≠ 0) :
    Room P.m P.Y (1 / 7) l ∧ ∀ i, P.m / 8 ≤ (l i).1 ∧ (l i).1 ≤ 8 * P.Y ∧ ‖(l i).2.1‖ ≤ 8 * P.Y ∧ ‖(l i).2.2‖ ≤ 𝒟.κ := by
  have h1 : 𝒟.χ n l * ∏ i, 𝒟.ρ (l i) ≠ 0 := fun h0 => h (by unfold cutB; rw [h0, Complex.ofReal_zero])
  refine ⟨by_contra fun h2 => h1 (by rw [𝒟.χ_zero n l h2, zero_mul]), fun i => 𝒟.ρ_zero _ ?_⟩
  exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h1) i (Finset.mem_univ i)

lemma cutB_smooth (𝒟 : OpData P) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutB 𝒟 n) := by
  refine Complex.ofRealCLM.contDiff.comp ((𝒟.χ_smooth n).mul (contDiff_prod fun i _ => 𝒟.ρ_smooth.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt) i).contDiff))

lemma cutB_compact (𝒟 : OpData P) (n : ℕ) : HasCompactSupport (cutB 𝒟 n) := by
  have hY := P.m_pos.trans_le P.Y_large
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin n → Pt) (max (8 * P.Y) 𝒟.κ)) fun l hl => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := (cutB_supp 𝒟 hl).2 i
  have hm := P.m_pos
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le (le_max_of_le_left ?_) (max_le (le_max_of_le_left h3) (le_max_of_le_right h4))
  rw [Real.norm_of_nonneg (by linarith)]; exact h2

/-- The bounds of the cutoffs, for all numbers of clusters up to `n₁`. -/
lemma cutB_bounds (𝒟 : OpData P) (n₁ : ℕ) : ∃ K : ℕ → ℝ, 𝒟.κ ≤ K 0 ∧ ∀ N, ∀ n ≤ n₁, ∀ l, ‖iteratedFDeriv ℝ N (cutB 𝒟 n) l‖ ≤ K N := by
  have h1 : ∀ N n : ℕ, ∃ C, ∀ l, ‖iteratedFDeriv ℝ N (cutB 𝒟 n) l‖ ≤ C := fun N n =>
    ((cutB_smooth 𝒟 n).continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support ((cutB_compact 𝒟 n).iteratedFDeriv N)
  choose C hC using h1
  refine ⟨fun N => 𝒟.κ + ∑ n ∈ Finset.range (n₁ + 1), |C N n|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun N n hn l => ?_⟩
  have h2 := Finset.single_le_sum (f := fun n => |C N n|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  exact ((hC N n l).trans (le_abs_self _)).trans (h2.trans (le_add_of_nonneg_left 𝒟.κ_pos.le))

lemma cutB_isBlk (𝒟 : OpData P) {n₁ : ℕ} {K : ℕ → ℝ} (h0 : 𝒟.κ ≤ K 0) (hK : ∀ N, ∀ n ≤ n₁, ∀ l, ‖iteratedFDeriv ℝ N (cutB 𝒟 n) l‖ ≤ K N) {L : ℝ} (hL : 1 ≤ L) {n : ℕ} (hn : n ≤ n₁) (z : Fin n → Plane) :
    IsBlk P K L 1 (W := Unit) (W' := Unit) (fun _ => z) (fun _ => z) fun _ _ => cutB 𝒟 n := by
  have hY := P.m_pos.trans_le P.Y_large
  have hb : ∀ N (l : Fin n → Pt) (s : Finset Unit), ∑ _w ∈ s, ‖iteratedFDeriv ℝ N (cutB 𝒟 n) l‖ ≤ K N * 1 * L ^ (P.δ * N) := by
    intro N l s
    have h1 := hK N n hn l
    have h2 : (1 : ℝ) ≤ L ^ (P.δ * N) := Real.one_le_rpow hL (mul_nonneg P.δ_pos.le (Nat.cast_nonneg _))
    have h3 : (s.card : ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_univ s)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h4 := norm_nonneg (iteratedFDeriv ℝ N (cutB 𝒟 n) l)
    calc (s.card : ℝ) * ‖iteratedFDeriv ℝ N (cutB 𝒟 n) l‖ ≤ 1 * K N := mul_le_mul h3 h1 h4 zero_le_one
      _ = K N * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (h4.trans h1)
  exact ⟨by linarith, zero_le_one, fun _ _ _ => rfl, fun _ _ => cutB_smooth 𝒟 n,
    fun _ _ l hl => ⟨room_mono P.m_pos hY (by norm_num) (by norm_num) (cutB_supp 𝒟 hl).1, fun i => ((cutB_supp 𝒟 hl).2 i).2.2.2.trans h0⟩, fun N _ l s => hb N l s, fun N _ l s => hb N l s⟩

lemma famSingle_self {I : Idx} (w : I.W) (x : T.HH (I.ι w)) : T.famSingle I w x w = x := by
  exact @Pi.single_eq_same I.W (fun w => T.HH (I.ι w)) _ (fun a b => Classical.propDecidable (a = b)) w x

/-- A bound for one quantized function. -/
lemma quant_norm_le {K : ℕ → ℝ} {n₁ : ℕ} {C : ℝ} (h : ∀ L ≥ 1, ∀ (W W' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (F : W → W' → (Fin n → Pt) → ℂ) (A : ℝ), n ≤ n₁ → IsBlk P K L A z z' F →
    ‖blkOp T z L F‖ ≤ C * A * L ^ (5 * n₁ * P.δ) ∧ ∀ (v : T.Fam (Idx.pts W n)) (w' : W'), (Summable fun w => T.quant (z w) L (F w w') (v w)) ∧ (blkOp T z L F v) w' = ∑' w, T.quant (z w) L (F w w') (v w) ∧
      ∀ w (x : T.HH (Fin n)), T.quant (z w) L (F w w') x = ∫ a, hatF (F w w') a • T.expoN (z w) L a x)
    {L : ℝ} (hL : 1 ≤ L) {n : ℕ} (hn : n ≤ n₁) {z : Fin n → Plane} {F : (Fin n → Pt) → ℂ} {A : ℝ} (hF : IsBlk P K L A (W := Unit) (W' := Unit) (fun _ => z) (fun _ => z) fun _ _ => F) (x : T.HH (Fin n)) :
    ‖T.quant z L F x‖ ≤ C * A * L ^ (5 * n₁ * P.δ) * ‖x‖ := by
  obtain ⟨h1, h2⟩ := h L hL Unit Unit n (fun _ => z) (fun _ => z) (fun _ _ => F) A hn hF
  set v := T.famSingle (Idx.pts Unit n) () x with hv
  have h3 := (h2 v ()).2.1
  have h4 : v () = x := famSingle_self (I := Idx.pts Unit n) () x
  have h5 : (∑' w : Unit, T.quant z L F (v w)) = T.quant z L F x := by
    rw [tsum_eq_single () (fun b hb => absurd rfl hb)]
    exact congrArg _ h4
  have h6 : (blkOp T (fun _ : Unit => z) L (fun _ _ : Unit => F) v) () = T.quant z L F x := h3.trans h5
  rw [← h6]
  refine (lp.norm_apply_le_norm (by norm_num) _ ()).trans ?_
  refine ((blkOp T (fun _ : Unit => z) L fun _ _ : Unit => F).le_of_opNorm_le h1 v).trans_eq ?_
  exact congrArg _ ((T.famSingle (Idx.pts Unit n) ()).norm_map x)

/-! ### The names of the parts -/

lemma names_card {𝒯 : Cutting} {ι : Type} (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) : (Fintype.card (Names 𝒯 (ι := ι) 𝒩 n) : ℝ) ≤ (𝒩.card : ℝ) ^ n := by
  classical
  have h := Fintype.card_le_of_injective (fun (p : Names 𝒯 (ι := ι) 𝒩 n) (i : Fin n) => (⟨p.1 i, p.2.2 i⟩ : 𝒩)) fun p q h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h
  exact_mod_cast h

/-- The part of the name `q` after the quantized cutoffs. -/
noncomputable def cutPart (𝒟 : OpData P) (L : ℝ) {𝒯 : Cutting} {ι : Type} [Fintype ι] {𝒩 : Finset (ι × 𝒯.Z)} {n : ℕ} (q : Names 𝒯 (ι := ι) 𝒩 n) (u : T.HH ι) : T.HH (Fin n) :=
  T.quant q.base L (cutB 𝒟 n) (Em.part q.fac q.cell u)

open Classical in
/-- **The operator of a symbol that renames the factors**, as a sum over the parts. -/
lemma entry_relabel (𝒟 : OpData P) {𝒯 : Cutting} (L : ℝ) {ι κ : Type} [Fintype ι] [Fintype κ] {𝒩 : Finset (ι × 𝒯.Z)} {𝒩' : Finset (κ × 𝒯.Z)} (β : ι → κ)
    {Ψ : ∀ n : ℕ, (Fin n → ι) → (Fin n → κ) → (Fin n → Pt) → ℂ}
    (h1 : ∀ n (o : Fin n → ι) (c : Fin n → 𝒯.Z) (t : Fin n → κ) l, (∀ i, (o i, c i) ∈ 𝒩) → 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ n o t) l = if t = β ∘ o ∧ Function.Surjective o then cutB 𝒟 n l else 0)
    (h2 : ∀ n (o : Fin n → ι) (c : Fin n → 𝒯.Z) (t : Fin n → κ) l, (∀ i, (o i, c i) ∈ 𝒩) → 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ n o t) l ≠ 0 → ∀ i, (t i, c i) ∈ 𝒩') (u : T.HH ι) :
    entry Em 𝒟 𝒯 L 𝒩 𝒩' Ψ u = ∑ n : Fin (P.n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ q : Names 𝒯 (ι := ι) 𝒩 n, if Function.Surjective q.fac then Em.readH (β ∘ q.fac) q.cell (cutPart Em 𝒟 L q u) else 0 := by
  unfold entry
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [_root_.smul_apply, _root_.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [_root_.sum_apply, Finset.sum_eq_single (β ∘ q.fac)]
  · by_cases hs : Function.Surjective q.fac
    · rw [if_pos hs]
      have e1 : 𝒟.blk L q.base (Ψ n q.fac (β ∘ q.fac)) = cutB 𝒟 n := funext fun l => by
        have := h1 n q.fac (fun i => (q.1 i).2) (β ∘ q.fac) l fun i => q.2.2 i
        rw [if_pos ⟨rfl, hs⟩] at this; exact this
      by_cases h : ∃ l, cutB 𝒟 n l ≠ 0
      · obtain ⟨l, hl⟩ := h
        rw [if_pos (h2 n q.fac (fun i => (q.1 i).2) (β ∘ q.fac) l (fun i => q.2.2 i) (by have := congrFun e1 l; exact fun h0 => hl (this.symm.trans h0)))]
        rw [e1]; rfl
      · have h0 : cutB 𝒟 n = fun _ => 0 := funext fun l => by_contra fun hl => h ⟨l, hl⟩
        unfold cutPart
        rw [e1, h0, quant_zero]
        split_ifs <;> simp
    · rw [if_neg hs]
      have e1 : 𝒟.blk L q.base (Ψ n q.fac (β ∘ q.fac)) = fun _ => 0 := funext fun l => by
        have := h1 n q.fac (fun i => (q.1 i).2) (β ∘ q.fac) l fun i => q.2.2 i
        rw [if_neg fun h => hs h.2] at this; exact this
      rw [e1, quant_zero]
      split_ifs <;> simp
  · intro t _ ht
    have e1 : 𝒟.blk L q.base (Ψ n q.fac t) = fun _ => 0 := funext fun l => by
      have := h1 n q.fac (fun i => (q.1 i).2) t l fun i => q.2.2 i
      rw [if_neg fun h => ht h.1] at this; exact this
    rw [e1, quant_zero]
    split_ifs <;> simp
  · exact fun h => absurd (Finset.mem_univ _) h

lemma opCut_single {𝒟 : OpData P} {𝒯 : Cutting} {L : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {𝒩 : Lists 𝒯 (Idx.single ι)} {𝒩' : Lists 𝒯 (Idx.single κ)} {Ψ : Sym (Idx.single ι) (Idx.single κ)}
    (h : ∀ (v : T.Fam (Idx.single ι)) (z : (Idx.single κ).W), (Summable fun w => (𝒟.ends T ((Idx.single κ).ι z)) (entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) (fun n o t l => Ψ w z n o t l) (𝒟.ends T ((Idx.single ι).ι w) (v w)))) ∧
      opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v z = ∑' w, (𝒟.ends T ((Idx.single κ).ι z)) (entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) (fun n o t l => Ψ w z n o t l) (𝒟.ends T ((Idx.single ι).ι w) (v w)))) (v : T.Fam (Idx.single ι)) :
    (opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v () : T.HH κ) = 𝒟.ends T κ (entry Em 𝒟 𝒯 L (ι := ι) (κ := κ) (𝒩 ()) (𝒩' ()) (fun n o t l => Ψ () () n o t l) (𝒟.ends T ι (v ()))) := by
  have h0 : ∀ f : Unit → T.HH κ, ∑' w, f w = f () := fun f => tsum_eq_single () fun b hb => absurd rfl hb
  exact (h v ()).2.trans (h0 _)

/-! ### The geometry of the cells near the region -/

/-- The cells of the list lie near the region `B`. -/
def NearB (𝒯 : Cutting) (r : ℝ) {ι : Type} (B : Set (ι × Plane)) (𝒩 : Finset (ι × 𝒯.Z)) : Prop := ∀ x ∈ 𝒩, ∃ x₀ ∈ 𝒯.D x.2, ∃ y, (x.1, y) ∈ B ∧ dist x₀ y ≤ r

lemma near_nearB (𝒟 : OpData P) (L : ℝ) (j : ℕ) {ι : Type} [Fintype ι] (B : Set (ι × Plane)) : NearB (𝒟.grid L j) (𝒟.ε₁ * L) B (𝒟.near L j B) := by
  classical
  intro x hx
  unfold OpData.near at hx
  split_ifs at hx with h
  · rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨-, x₀, h1, y, h2, h3⟩ := hx
    exact ⟨x₀, h1, y, h2, h3⟩
  · exact absurd hx (Finset.notMem_empty _)

lemma nearB_cell {𝒯 : Cutting} {r d : ℝ} (hF : 𝒯.Fits r d) {ι : Type} {B : Set (ι × Plane)} {𝒩 : Finset (ι × 𝒯.Z)} (h : NearB 𝒯 r B 𝒩) {i : ι} {c : 𝒯.Z} (hc : (i, c) ∈ 𝒩) {x : Plane} (hx : x ∈ 𝒯.D c) :
    ∃ y, (i, y) ∈ B ∧ dist x y ≤ 3 * r := by
  obtain ⟨x₀, h1, y, h2, h3⟩ := h _ hc
  refine ⟨y, h2, ?_⟩
  have a1 : dist x (𝒯.z c) ≤ r := hF.small c hx
  have a2 : dist x₀ (𝒯.z c) ≤ r := hF.small c h1
  calc dist x y ≤ dist x (𝒯.z c) + dist (𝒯.z c) x₀ + dist x₀ y := dist_triangle4 _ _ _ _
    _ ≤ r + r + r := by rw [dist_comm (𝒯.z c)]; gcongr
    _ = _ := by ring

lemma nearB_base {𝒯 : Cutting} {r d : ℝ} (hF : 𝒯.Fits r d) {ι : Type} {B : Set (ι × Plane)} {𝒩 : Finset (ι × 𝒯.Z)} (h : NearB 𝒯 r B 𝒩) {i : ι} {c : 𝒯.Z} (hc : (i, c) ∈ 𝒩) :
    ∃ y, (i, y) ∈ B ∧ dist (𝒯.z c) y ≤ 2 * r := by
  obtain ⟨x₀, h1, y, h2, h3⟩ := h _ hc
  refine ⟨y, h2, ?_⟩
  have a2 : dist x₀ (𝒯.z c) ≤ r := hF.small c h1
  calc dist (𝒯.z c) y ≤ dist (𝒯.z c) x₀ + dist x₀ y := dist_triangle _ _ _
    _ ≤ r + r := by rw [dist_comm (𝒯.z c)]; gcongr
    _ = _ := by ring

lemma ptAt_near (z : Plane) {L E k₀ m₀ : ℝ} (hL : 0 ≤ L) (hm : 0 < m₀) (hE : m₀ ≤ E) {k : Graf.V2} (hk : ‖k‖ ≤ k₀) : dist (toPlane (!₂[z.1, z.2] + (L / E) • k)) z ≤ L * (k₀ / m₀) := by
  have hE0 : 0 < E := hm.trans_le hE
  have hk0 : 0 ≤ k₀ := (norm_nonneg _).trans hk
  have h1 : ∀ i, |(L / E) * k i| ≤ L * (k₀ / m₀) := fun i => by
    have h2 : |k i| ≤ k₀ := (PiLp.norm_apply_le k i : ‖k i‖ ≤ ‖k‖).trans hk
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ L / E)]
    calc L / E * |k i| ≤ L / m₀ * k₀ := by gcongr
      _ = _ := by ring
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  unfold toPlane
  constructor
  · have := h1 0; simpa using this
  · have := h1 1; simpa using this

/-- The value of a block of a symbol that renames the factors near `B`. -/
lemma blk_relabel (𝒟 : OpData P) {L : ℝ} (hL : 0 ≤ L) {𝒯 : Cutting} {d : ℝ} (hF : 𝒯.Fits (𝒟.ε₁ * L) d) {ι κ : Type} {B : Set (ι × Plane)} {𝒩 : Finset (ι × 𝒯.Z)} (h𝒩 : NearB 𝒯 (𝒟.ε₁ * L) B 𝒩) {n : ℕ} {o : Fin n → ι} {c : Fin n → 𝒯.Z}
    (hoc : ∀ i, (o i, c i) ∈ 𝒩) {F : (Fin n → Pt) → ℂ} {a : ℂ} (h : ∀ l, Room P.m P.Y (1 / 6) l → InReg (nbhd (𝒟.reach * L) B) o l → F l = a) (l : Fin n → Pt) :
    𝒟.blk L (fun i => 𝒯.z (c i)) F l = cutB 𝒟 n l * a := by
  have _ := κ
  rw [blk_eq]
  by_cases h0 : cutB 𝒟 n l = 0
  · rw [h0, zero_mul, zero_mul]
  obtain ⟨h1, h2⟩ := cutB_supp 𝒟 h0
  have hm := P.m_pos
  have hY := hm.trans_le P.Y_large
  have hκ := 𝒟.κ_pos
  have hε := 𝒟.ε₁_pos
  congr 1
  refine h _ ?_ fun i => ?_
  · exact room_mono hm hY (by norm_num) (by norm_num) (r := 1 / 7) ⟨fun c => h1.1 c, h1.2⟩
  · obtain ⟨y, hy, hyd⟩ := nearB_base hF h𝒩 (hoc i)
    refine ⟨y, hy, ?_⟩
    have a1 := (h1.1 i).1
    have a2 := ptAt_near (𝒯.z (c i)) (L := L) (E := (l i).1) (k₀ := 𝒟.κ) (m₀ := P.m / 2) hL (by positivity) (by linarith) (h2 i).2.2.2
    calc dist (toPlane (ptAt (𝒯.z (c i)) L (l i)).2.2) y ≤ dist (toPlane (ptAt (𝒯.z (c i)) L (l i)).2.2) (𝒯.z (c i)) + dist (𝒯.z (c i)) y := dist_triangle _ _ _
      _ ≤ L * (𝒟.κ / (P.m / 2)) + 2 * (𝒟.ε₁ * L) := add_le_add a2 hyd
      _ = (2 * 𝒟.κ * (1 / P.m) + 2 * 𝒟.ε₁) * L := by ring
      _ ≤ 𝒟.reach * L := by
          refine mul_le_mul_of_nonneg_right ?_ hL
          unfold OpData.reach
          have : 0 ≤ 𝒟.κ * (1 / P.m) := by positivity
          nlinarith

end

end IsingCompleteness.Spc
