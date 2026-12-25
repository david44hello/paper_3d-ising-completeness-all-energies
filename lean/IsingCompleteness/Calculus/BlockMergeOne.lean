-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockMergeSum
public import IsingCompleteness.Calculus.BlockVanish

/-!
# One vector and one symbol

The vanishing theorem of `BlockMergeVan.lean` for the states of the calculus of blocks. The cutoff `Θ` of the positions comes from `blk_one`, the cutoff of the energies and momenta is exact.
-/

@[expose] public section

namespace IsingCompleteness.Merge
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Quant LimB Steps

section
variable {P : CalcParam}

/-- A smooth cutoff of all variables of `n` clusters. -/
theorem exists_cutK (P : CalcParam) (n : ℕ) {r : ℝ} (hr : 0 < r) : ∃ Θ : (Fin n → Pt) → ℂ, ContDiff ℝ (⊤ : ℕ∞) Θ ∧ HasCompactSupport Θ ∧ (∀ l, Room P.m P.Y (1 / 8) l → (∀ i, ‖(l i).2.2‖ ≤ r) → Θ l = 1) ∧
    ∀ l, Θ l ≠ 0 → Room P.m P.Y (1 / 6) l ∧ ∀ i, ‖(l i).2.2‖ ≤ 2 * r := by
  have hm := P.m_pos
  have hY : 0 < P.Y := hm.trans_le P.Y_large
  have hε := P.ε₀_pos
  set t := P.ε₀ / (100 * (2 + 1 / P.m)) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨𝒟, -, -⟩ := exists_opData P t t ht0 ht0 (le_of_eq (by rw [ht]; field_simp; ring))
  let b : ContDiffBump (0 : Graf.V2) := ⟨r, 2 * r, hr, by linarith⟩
  have h0 : ∀ l : Fin n → Pt, ((𝒟.χ n l * ∏ i, b (l i).2.2 : ℝ) : ℂ) ≠ 0 → Room P.m P.Y (1 / 6) l ∧ ∀ i, ‖(l i).2.2‖ ≤ 2 * r := fun l hl => by
    have h1 : 𝒟.χ n l * ∏ i, b (l i).2.2 ≠ 0 := fun h => hl (by rw [h, Complex.ofReal_zero])
    constructor
    · refine Room.mono hm hY (r := 1 / 7) (by norm_num) (by norm_num) ?_
      by_contra hc
      exact left_ne_zero_of_mul h1 (𝒟.χ_zero n l hc)
    · intro i
      have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h1) i (Finset.mem_univ i)
      have h3 : (l i).2.2 ∈ Metric.ball (0 : Graf.V2) b.rOut := by rw [← b.support_eq]; exact h2
      exact (mem_ball_zero_iff.1 h3).le
  refine ⟨fun l => ((𝒟.χ n l * ∏ i, b (l i).2.2 : ℝ) : ℂ), ?_, ?_, fun l h1 h2 => ?_, h0⟩
  · refine Complex.ofRealCLM.contDiff.comp ((𝒟.χ_smooth n).mul (contDiff_prod fun i _ => b.contDiff.comp ?_))
    fun_prop
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin n → Pt) (2 * P.Y + 2 * r)) fun l hl => ?_
    by_contra hc
    obtain ⟨h1, h2⟩ := h0 l hc
    refine hl (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_))
    obtain ⟨h3, h4⟩ := Blk.room_bound h1 i
    exact pt_norm_le (h3.trans (by linarith)) (h4.trans (by linarith)) ((h2 i).trans (by linarith))
  · simp only
    rw [𝒟.χ_one n l h1, Finset.prod_eq_one fun i _ => b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (h2 i)), one_mul, Complex.ofReal_one]

theorem room_open (n : ℕ) (m Y r : ℝ) : IsOpen {l : Fin n → Pt | Room m Y r l} := by
  have h1 : {l : Fin n → Pt | Room m Y r l} = (⋂ c, ({l : Fin n → Pt | (1 - r) * m < (l c).1} ∩ {l | ‖(l c).2.1‖ < (1 + r) * (l c).1})) ∩ {l | ∑ c, (l c).1 < (1 + r) * Y} := by
    ext l; simp [Room, Set.mem_iInter]
  rw [h1]
  refine (isOpen_iInter_of_finite fun c => (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))).inter (isOpen_lt (by fun_prop) continuous_const)

/-- Points whose energies and momenta are in the support of the exact cutoff have room. -/
theorem room_of_setE {n : ℕ} {m Y : ℝ} (hm : 0 < m) (hY : 0 < Y) {l : Quant.Par n} (h : piE n l ∈ setE n m Y) : Room m Y (1 / 8) (eP (Fin n) l) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨h3, h4⟩ := h1 c
    change 9 / 10 * m ≤ l (c, 0) at h3
    change l (c, 1) ^ 2 + l (c, 2) ^ 2 ≤ 6 / 5 * l (c, 0) ^ 2 at h4
    have hE : 0 < l (c, 0) := by linarith
    constructor
    · change (1 - 1 / 8) * m < l (c, 0); linarith
    · change ‖(!₂[l (c, 1), l (c, 2)] : Graf.V2)‖ < (1 + 1 / 8) * l (c, 0)
      rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by positivity)]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      change l (c, 1) ^ 2 + l (c, 2) ^ 2 < _
      nlinarith [sq_pos_of_pos hE]
  · change ∑ c, l (c, 0) ≤ 111 / 100 * Y at h2
    change ∑ c, l (c, 0) < (1 + 1 / 8) * Y
    linarith

theorem delta_le (P : CalcParam) : P.δ ≤ 1 / 16000 := by
  have hm := P.m_pos
  have h1 : 1 ≤ P.Y / P.m := (one_le_div hm).2 P.Y_large
  have h2 : (2 : ℝ) ^ 4 ≤ (1 + P.Y / P.m) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have h3 := P.δ_small
  have h4 := P.δ_pos
  nlinarith

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- The approximation of a state by a family of occupied vectors with bounded energies (as `Steps.state_low`). -/
theorem low_state {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) : ∃ u : T.Fam I, (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y) (u w)) ∧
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

/-- The vector of the member `w` of a family. -/
noncomputable def cmp {W : Type} {n : ℕ} (v : T.Fam (Idx.pts W n)) (w : W) : T.HH (Fin n) := v w

theorem cmp_sub {W : Type} {n : ℕ} (v u : T.Fam (Idx.pts W n)) (w : W) : cmp (v - u) w = cmp v w - cmp u w := rfl

theorem cmp_norm {W : Type} {n : ℕ} (v : T.Fam (Idx.pts W n)) (w : W) : ‖cmp v w‖ ≤ ‖v‖ := lp.norm_apply_le_norm (by norm_num) v w

/-- A smooth cutoff that acts as the identity on localized states. -/
theorem exists_theta (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (n : ℕ) (s : ℝ), 0 < s → s ≤ P.ε₀ → ∃ (Θ : (Fin n → Pt) → ℂ) (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ) (hΘs : HasCompactSupport Θ),
    (∀ l ∈ tsupport Θ, ∀ i, ‖(l i).2.2‖ ≤ 2 * (C₁ * s)) ∧ ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (hL : L ≠ 0) (y : Unit → Fin n → Plane) (q : ℝ) (v : T.Fam (Idx.pts Unit n)), IsState Em c L (21 / 20 * P.Y) q (ptReg y (s * L)) v →
      ‖(datL (T.HH (Fin n)) hΘ hΘs (ContinuousLinearMap.id ℝ _)).op (Gam T (y ()) L hL) (cmp v ()) - cmp v ()‖ ≤ C * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, hone⟩ := blk_one Em (P := P) hIn hω hm
  refine ⟨C₁, hC₁, fun n s hs hsε => ?_⟩
  have hr : 0 < C₁ * s := by positivity
  obtain ⟨Θ, hΘ, hΘs, h1, h2⟩ := exists_cutK P n hr
  refine ⟨Θ, hΘ, hΘs, ?_, fun c hc N => ?_⟩
  · have hcl : IsClosed {l : Fin n → Pt | ∀ i, ‖(l i).2.2‖ ≤ 2 * (C₁ * s)} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    exact fun l hl => closure_minimal (fun l hl => (h2 l hl).2) hcl hl
  · have hb : ∀ k : ℕ, ∃ B, ∀ l, ‖iteratedFDeriv ℝ k Θ l‖ ≤ B := fun k => (hΘs.iteratedFDeriv k).exists_bound_of_continuous (hΘ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    choose B hB using hb
    set K : ℕ → ℝ := fun k => |B k| + 2 * (C₁ * s) with hK
    obtain ⟨C, L₀, hstep⟩ := hone K n s 0 hs hsε c hc N
    refine ⟨|C|, max 1 L₀, abs_nonneg _, le_max_left _ _, fun L hL hL0 y q v hv => ?_⟩
    have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
    have hLp : 0 < L := by linarith
    have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
    have hK1 : ∀ (k : ℕ) (l : Fin n → Pt), ‖iteratedFDeriv ℝ k Θ l‖ ≤ K k * 1 * L ^ (P.δ * k) := fun k l => by
      have a1 : ‖iteratedFDeriv ℝ k Θ l‖ ≤ K k := (hB k l).trans ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
      have a2 : 1 ≤ L ^ (P.δ * k) := Real.one_le_rpow hL1 (mul_nonneg P.δ_pos.le (Nat.cast_nonneg _))
      rw [mul_one]
      exact a1.trans (le_mul_of_one_le_right ((norm_nonneg _).trans a1) a2)
    have hK0 : ∀ k : ℕ, 0 ≤ K k * 1 * L ^ (P.δ * k) := fun k => (norm_nonneg _).trans (hK1 k 0)
    have hblk : IsBlk P K L 1 y y fun _ _ : Unit => Θ :=
      { scale_pos := hLp
        amp := zero_le_one
        base := fun _ _ _ => rfl
        smooth := fun _ _ => hΘ
        supp := fun _ _ l hl => ⟨(h2 l hl).1, fun i => ((h2 l hl).2 i).trans (le_add_of_nonneg_left (abs_nonneg _))⟩
        row := fun k _ l t => by
          rcases Finset.eq_empty_or_nonempty t with ht | ht
          · rw [ht, Finset.sum_empty]; exact hK0 k
          · have : t = Finset.univ := Finset.eq_univ_iff_forall.2 fun x => by obtain ⟨x', hx'⟩ := ht; exact Subsingleton.elim x' x ▸ hx'
            rw [this, Finset.univ_unique, Finset.sum_singleton]; exact hK1 k l
        col := fun k _ l t => by
          rcases Finset.eq_empty_or_nonempty t with ht | ht
          · rw [ht, Finset.sum_empty]; exact hK0 k
          · have : t = Finset.univ := Finset.eq_univ_iff_forall.2 fun x => by obtain ⟨x', hx'⟩ := ht; exact Subsingleton.elim x' x ▸ hx'
            rw [this, Finset.univ_unique, Finset.sum_singleton]; exact hK1 k l }
    have h3 := hstep L ((le_max_right _ _).trans hL) Unit n y (fun _ => Θ) q v (fun _ _ => Θ) le_rfl hblk (fun w w' h => absurd (Subsingleton.elim w w') h) (fun _ => rfl) hv (fun _ l a1 a2 => h1 l a1 a2)
    obtain ⟨C', hap⟩ := blk_apply (T := T) (P := P) K n
    obtain ⟨-, h4, h5⟩ := (hap L hL1 Unit Unit n y y (fun _ _ => Θ) 1 le_rfl hblk).2 v ()
    have h6 : cmp (blkOp T y L (fun _ _ : Unit => Θ) v) () = (datL (T.HH (Fin n)) hΘ hΘs (ContinuousLinearMap.id ℝ _)).op (Gam T (y ()) L hL0) (cmp v ()) := by
      rw [op_datL]
      exact Eq.trans h4 ((tsum_eq_single () fun w hw => absurd (Subsingleton.elim w ()) hw).trans (h5 _ _))
    have h7 := cmp_norm (blkOp T y L (fun _ _ : Unit => Θ) v - v) ()
    rw [cmp_sub, h6] at h7
    refine h7.trans (h3.trans ?_)
    have h8 : 0 ≤ L ^ (-(N : ℝ)) := Real.rpow_nonneg hLp.le _
    have h9 := le_abs_self C
    gcongr

set_option maxHeartbeats 800000 in
/-- **One vector and one symbol.** -/
theorem single (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (n : ℕ) (s : ℝ), 0 < s → s ≤ P.ε₀ → ∀ c > 0, ∀ N d : ℕ, ∃ (M : ℕ) (C L₀ : ℝ), 0 ≤ C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (hL : L ≠ 0) (y : Unit → Fin n → Plane) (q : ℝ)
    (v : T.Fam (Idx.pts Unit n)), IsState Em c L (21 / 20 * P.Y) q (ptReg y (s * L)) v → ∀ σ : Dat (Quant.Par n) (Bd (T.HH (Fin n))), σ.Comm (Gam T (y ()) L hL) →
      (∀ l, Room P.m P.Y (1 / 8) (eP (Fin n) l) → (∀ i, ‖(eP (Fin n) l i).2.2‖ ≤ C₁ * s) → σ.sym l = 0) →
        ‖σ.op (Gam T (y ()) L hL) (cmp v ())‖ ≤ C * σ.momN (M + 1) * L ^ (-((N : ℝ) + P.δ * ((M + 1 : ℕ) + d))) * q := by
  obtain ⟨C₁, hC₁, hth⟩ := exists_theta Em (P := P) hIn hω hm
  refine ⟨3 * C₁, by linarith, fun n s hs hsε c hc N d => ?_⟩
  have hY : 0 < P.Y := P.m_pos.trans_le P.Y_large
  obtain ⟨Θ, hΘ, hΘs, htsupp, hid⟩ := hth n s hs hsε
  set M : ℕ := 16000 * N + d with hM
  set N₁ : ℕ := N + (M + 1) + d with hN₁
  obtain ⟨C₂, L₂, hC₂, hL₂, hid⟩ := hid c hc N₁
  obtain ⟨C₃, hC₃, hvan⟩ := vanish_one Em hIn hω n (21 / 20 * P.Y) s c P.Y (by positivity) hs hc hY (by linarith) hΘ hΘs M N₁
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.1 (hvan.and (ev_negl 0 c (1 / 20) 0 N₁ hc le_rfl (by norm_num)))
  set t := (datL (T.HH (Fin n)) hΘ hΘs (ContinuousLinearMap.id ℝ _)).momN 0 with ht
  have ht0 : 0 ≤ t := Dat.momN_nonneg _ _
  refine ⟨M, C₃ * (6 + (C₂ + (t + 1))) + 1, max L₂ L₃, by positivity, hL₂.trans (le_max_left _ _), fun L hL hL0 y q v hv σ hσ hsym => ?_⟩
  have hL2 : L₂ ≤ L := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ L := hL₂.trans hL2
  have hLp : 0 < L := by linarith
  obtain ⟨hvan, -, hneg⟩ := hL₃ L ((le_max_right _ _).trans hL)
  rw [zero_mul, Real.exp_zero, one_mul] at hneg
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  set Γ := Gam T (y ()) L hL0 with hΓ
  set v₀ : T.HH (Fin n) := cmp v () with hv₀
  set ε := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (Real.rpow_nonneg hLp.le _)))
  -- the approximation with bounded energies
  obtain ⟨u, hu, hvu⟩ := low_state Em hv
  set u₀ : T.HH (Fin n) := cmp u () with hu₀
  have hvu₀ : ‖v₀ - u₀‖ ≤ q * ε := by
    have h1 := cmp_norm (v - u) ()
    rw [cmp_sub] at h1
    exact h1.trans hvu
  have hvn : ‖v₀‖ ≤ q := (cmp_norm v ()).trans hv.norm
  have htail : ‖Em.emb _ v₀ - S.KE ω (balls (y ()) fun _ => s * L) (Em.emb _ v₀)‖ ≤ q * ε := by
    have h1 := (hv.summable.le_tsum () fun _ _ => sq_nonneg _).trans hv.tail
    exact le_of_abs_le (abs_le_of_sq_le_sq h1 (by positivity))
  have hlev : Lev Em (y ()) (21 / 20 * P.Y) (s * L) (ε * (3 * q)) (3 * q) u₀ := by
    refine ⟨(hu ()).1, (hu ()).2, ?_, ?_⟩
    · have e : Em.emb (Fin n) u₀ - S.KE ω (balls (y ()) fun _ => s * L) (Em.emb _ u₀) = (Em.emb _ v₀ - S.KE ω (balls (y ()) fun _ => s * L) (Em.emb _ v₀)) -
          (Em.emb _ (v₀ - u₀) - S.KE ω (balls (y ()) fun _ => s * L) (Em.emb _ (v₀ - u₀))) := by simp only [map_sub]; abel
      change ‖_‖ ≤ _
      rw [e]
      have h2 : ‖Em.emb (Fin n) (v₀ - u₀) - S.KE ω (balls (y ()) fun _ => s * L) (Em.emb _ (v₀ - u₀))‖ ≤ q * ε :=
        (LimB.norm_sub_KE_le S _ _).trans ((le_of_eq ((Em.emb _).norm_map _)).trans hvu₀)
      refine (norm_sub_le _ _).trans ((add_le_add htail h2).trans ?_)
      nlinarith [mul_nonneg hq hε0.le]
    · have h2 : ‖u₀‖ ≤ ‖v₀‖ + ‖v₀ - u₀‖ := by
        have := norm_sub_le v₀ (v₀ - u₀)
        rwa [sub_sub_cancel] at this
      nlinarith
  -- the cutoff
  set p := L ^ (-((N : ℝ) + P.δ * ((M + 1 : ℕ) + d))) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hLp _
  have hδ := delta_le P
  have hδ0 := P.δ_pos
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hMr : ((M + 1 : ℕ) : ℝ) = 16000 * N + d + 1 := by rw [hM]; push_cast; ring
  have hpa : L ^ (-(((M + 1 : ℕ) : ℝ) / 4000)) ≤ p := rpow_le_rpow_of hL1 (by rw [hMr]; nlinarith)
  have hpb : L ^ (-(N₁ : ℝ)) ≤ p := rpow_le_rpow_of hL1 (by
    have e : (N₁ : ℝ) = N + ((M + 1 : ℕ) : ℝ) + d := by rw [hN₁]; push_cast; ring
    have h0 : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [e]
    nlinarith)
  have hεp : ε ≤ p := hneg.trans hpb
  set Th := datL (T.HH (Fin n)) hΘ hΘs (ContinuousLinearMap.id ℝ _) with hTh
  have he₁ : ‖Th.op Γ u₀ - u₀‖ ≤ (C₂ + (t + 1)) * (p * q) := by
    have h1 := hid L hL2 hL0 y q v hv
    have e : Th.op Γ u₀ - u₀ = (Th.op Γ v₀ - v₀) - (Th.op Γ (v₀ - u₀) - (v₀ - u₀)) := by rw [map_sub]; abel
    have h2 : ‖Th.op Γ (v₀ - u₀)‖ ≤ t * (q * ε) := ((Th.op Γ).le_opNorm _).trans (mul_le_mul (Th.norm_op_le Γ) hvu₀ (norm_nonneg _) ht0)
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add h1 ((norm_sub_le _ _).trans (add_le_add h2 hvu₀))).trans ?_)
    have h3 : q * ε ≤ p * q := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hεp hq
    have h4 : C₂ * q * L ^ (-(N₁ : ℝ)) ≤ C₂ * (p * q) := by
      calc _ ≤ C₂ * q * p := by gcongr
        _ = _ := by ring
    have h5 : t * (q * ε) ≤ t * (p * q) := mul_le_mul_of_nonneg_left h3 ht0
    linarith
  -- the symbol vanishes near the support of the cutoffs
  have hdis : ∀ l, σ.VanAt l ∨ piE n l ∉ setE n T.m P.Y ∨ eP (Fin n) l ∉ tsupport Θ := fun l => by
    by_cases h1 : piE n l ∈ setE n T.m P.Y
    · by_cases h2 : eP (Fin n) l ∈ tsupport Θ
      · refine Or.inl ?_
        have hce : Continuous (eP (Fin n)) := (eP (Fin n)).toLinearMap.continuous_of_finiteDimensional
        have h3 : Room P.m P.Y (1 / 8) (eP (Fin n) l) := by rw [hm]; exact room_of_setE T.m_pos hY h1
        have h4 : ∀ᶠ l' in nhds l, Room P.m P.Y (1 / 8) (eP (Fin n) l') := ((room_open n P.m P.Y (1 / 8)).preimage hce).mem_nhds h3
        have hop : IsOpen {x : Fin n → Pt | ∀ i, ‖(x i).2.2‖ < 3 * C₁ * s} := by
          simp only [Set.setOf_forall]
          exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
        have h5 : ∀ᶠ l' in nhds l, ∀ i, ‖(eP (Fin n) l' i).2.2‖ < 3 * C₁ * s := (hop.preimage hce).mem_nhds fun i => by
          have := htsupp _ h2 i
          have h6 : 0 < C₁ * s := by positivity
          linarith
        filter_upwards [h4, h5] with l' h6 h7
        exact hsym l' h6 fun i => (h7 i).le
      · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h1)
  have hmain := hvan hL0 (y ()) (3 * q) ((C₂ + (t + 1)) * (p * q)) u₀ hlev he₁ σ hσ hdis
  set A := σ.momN (M + 1) with hA
  have hA0 : 0 ≤ A := σ.momN_nonneg _
  have hσ0 : σ.momN 0 ≤ A := σ.momN_mono (Nat.zero_le _)
  have h1 : ‖σ.op Γ (v₀ - u₀)‖ ≤ A * (p * q) := by
    refine ((σ.op Γ).le_opNorm _).trans (mul_le_mul ((σ.norm_op_le Γ).trans hσ0) (hvu₀.trans ?_) (norm_nonneg _) hA0)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hεp hq
  have h2 : ‖σ.op Γ u₀‖ ≤ C₃ * A * ((6 + (C₂ + (t + 1))) * (p * q)) := by
    refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h3 : (L ^ (-(((M + 1 : ℕ) : ℝ) / 4000)) + L ^ (-(N₁ : ℝ))) * (3 * q) ≤ (p + p) * (3 * q) := by gcongr
    linarith
  have e : σ.op Γ v₀ = σ.op Γ (v₀ - u₀) + σ.op Γ u₀ := by rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

end

end IsingCompleteness.Merge
