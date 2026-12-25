-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalNorms
public import IsingCompleteness.Slow.FinalRoom

/-!
# Functions of the total energy and momentum in the calculus

`value_total`: for a smooth function `G` of the total energy and momentum the operator of the symbol `G` is on states nearly the exact operator `famOp h`, where `h k` belongs to the function `G (κ₁ + ⋯ + κ_k)`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

/-! ### The total energy and momentum of a configuration -/

/-- An energy and a momentum as a point of `Vec3`. -/
noncomputable def mom3 : ℝ × Graf.V2 →L[ℝ] Vec3 :=
  LinearMap.mkContinuous { toFun := fun q => (q.2 0, q.2 1, q.1), map_add' := fun a b => by simp, map_smul' := fun c a => by simp } 1 fun q => by
    rw [one_mul]
    change ‖((q.2 0, q.2 1, q.1) : Vec3)‖ ≤ ‖q‖
    have h1 : ∀ i, ‖q.2 i‖ ≤ ‖q‖ := fun i => (PiLp.norm_apply_le q.2 i).trans (norm_snd_le q)
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (h1 0) (max_le (h1 1) (norm_fst_le q))

theorem norm_mom3_le (q : ℝ × Graf.V2) : ‖mom3 q‖ ≤ ‖q‖ := by
  have h := mom3.le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) q
  rwa [one_mul] at h

/-- Energy and momentum of a point. -/
noncomputable def ptV (p : Pt) : Vec3 := mom3 (p.1, p.2.1)

/-- The total energy and momentum. -/
noncomputable def totV {n : ℕ} (l : Fin n → Pt) : Vec3 := ∑ c, ptV (l c)

section
variable {m Y : ℝ} {n : ℕ}

theorem norm_ptV_le (hm : 0 < m) {l : Fin n → Pt} (hl : IsingCompleteness.Adm m Y l) (c : Fin n) : ‖ptV (l c)‖ ≤ 2 * (l c).1 := by
  have h0 := hl.pos hm c
  refine (norm_mom3_le _).trans ?_
  rw [Prod.norm_def]
  refine max_le ?_ (hl.1 c).2.le
  change ‖(l c).1‖ ≤ _
  rw [Real.norm_of_nonneg h0.le]; linarith

theorem norm_sum_ptV_le (hm : 0 < m) {l : Fin n → Pt} (hl : IsingCompleteness.Adm m Y l) (s : Finset (Fin n)) : ‖∑ c ∈ s, ptV (l c)‖ ≤ 4 * Y := by
  have h1 : ∑ c ∈ s, 2 * (l c).1 ≤ ∑ c, 2 * (l c).1 := Finset.sum_le_univ_sum_of_nonneg fun c => by have := hl.pos hm c; positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => norm_ptV_le hm hl c).trans (h1.trans ?_))
  rw [← Finset.mul_sum]
  linarith [hl.2]

theorem sum_ptV (s : Finset (Fin n)) (l : Fin n → Pt) : ∑ c ∈ s, ptV (l c) = mom3 (∑ c ∈ s, (l c).1, ∑ c ∈ s, (l c).2.1) := by
  have h : (∑ c ∈ s, (l c).1, ∑ c ∈ s, (l c).2.1) = ∑ c ∈ s, ((l c).1, (l c).2.1) := Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum])
  rw [h, map_sum]
  rfl

theorem totV_merge {n' : ℕ} {π : Fin n → Fin n'} {l : Fin n → Pt} {l' : Fin n' → Pt} (hM : MergedPts π l l') : totV l = totV l' := by
  have h : ∀ j, ptV (l' j) = ∑ c with π c = j, ptV (l c) := fun j => by rw [sum_ptV, ← (hM j).1, ← (hM j).2.1]; rfl
  unfold totV
  rw [Finset.sum_congr rfl fun j _ => h j]
  exact (Finset.sum_fiberwise _ _ _).symm

/-- The energy and momentum of the point `c` as a linear map. -/
noncomputable def ptL (c : Fin n) : (Fin n → Pt) →L[ℝ] Vec3 :=
  mom3.comp (((ContinuousLinearMap.fst ℝ ℝ (Graf.V2 × Graf.V2)).prod ((ContinuousLinearMap.fst ℝ Graf.V2 Graf.V2).comp (ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2)))).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt) c))

theorem ptL_apply (c : Fin n) (u : Fin n → Pt) : ptL c u = ptV (u c) := rfl

theorem norm_ptL_le (c : Fin n) : ‖ptL c‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul, ptL_apply]
  refine (norm_mom3_le _).trans (le_trans ?_ (norm_le_pi_norm u c))
  rw [Prod.norm_def]
  exact max_le (norm_pt_le (u c)).1 (norm_pt_le (u c)).2.1

theorem ptV_move (L : ℝ) (l u : Fin n → Pt) (c : Fin n) : ptV (movePts L l u c) = ptV (l c) + ptL c u := (map_add mom3 ((l c).1, (l c).2.1) ((u c).1, (u c).2.1))

end

/-- **Functions of the total energy and momentum are symbols.** -/
theorem isFun_tot (P : CalcParam) {G : Vec3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) : ∃ K : ℕ → ℝ, ∀ s L : ℝ, 1 ≤ L → IsFun P K s L 1 fun _ l => (G (totV l) : ℂ) := by
  obtain ⟨M, hM⟩ := exists_DB_of_compact (f := G) isOpen_univ hG.contDiffOn (isCompact_closedBall (0 : Vec3) (4 * P.Y)) (Set.subset_univ _)
  let M₁ : ℕ → ℝ := fun N => ⌊4 * P.Y / P.m⌋₊ * |if N = 0 then 4 * P.Y else 1|
  refine ⟨fun N => |compB M M₁ N|, fun s L hL => isFun_of_DB (M := compB M M₁) (g := fun _ l => G (totV l)) hL (fun n π l => ?_) (fun n l hl => ?_) fun n n' π l l' hπ hMe _ _ => ?_⟩
  · exact congrArg G (Equiv.sum_comp π fun c => ptV (l c))
  · have ha := hl.adm P.m_pos P.Y_large
    have h1 : DB M₁ (fun u => totV (movePts L l u)) 0 := by
      unfold totV
      refine DB.sum_le Finset.univ (M := fun N => if N = 0 then 4 * P.Y else 1) (fun c _ => ?_) (by rw [Finset.card_univ, Fintype.card_fin]; exact adm_n_le ha P.m_pos)
      have h2 := DB.affine (ptV (l c)) (ptL c) 0 (A := 4 * P.Y) (by
        rw [map_zero, add_zero]
        have := norm_sum_ptV_le P.m_pos ha {c}
        rwa [Finset.sum_singleton] at this) (norm_ptL_le c)
      exact h2.congr (Eventually.of_forall fun u => ptV_move L l u c)
    refine DB.comp (g := G) (f := fun u => totV (movePts L l u)) (hM _ ?_) h1
    have h3 : movePts L l 0 = l := by funext c; simp [movePts]
    rw [mem_closedBall_zero_iff, h3]
    exact norm_sum_ptV_le P.m_pos ha _
  · exact congrArg G (totV_merge hMe)

/-! ### The symbol of `Calculus.totals` -/

section
variable {I : Idx} {k : ℕ}

/-- Energy and momentum of the factor `i`. -/
noncomputable def facV {κ : Type} [DecidableEq κ] {n : ℕ} (o : Fin n → κ) (l : Fin n → Pt) (i : κ) : Vec3 := ∑ c with o c = i, ptV (l c)

theorem facV_totals {κ : Type} [DecidableEq κ] {n : ℕ} (o : Fin n → κ) (l : Fin n → Pt) (i : κ) : facV o l i = mom3 ((totals o l i).1, (totals o l i).2.1) := sum_ptV _ _

/-- The function in the field `totals` of `Calculus`. -/
noncomputable def totFun (h : 𝓢(Fin k → Vec3, ℂ)) (e : ∀ w, I.ι w ≃ Fin k) (w : I.W) (n : ℕ) (o : Fin n → I.ι w) (l : Fin n → Pt) : ℂ :=
  ∫ a : Fin k → Vec3, h a * Complex.exp (Complex.I * ((∑ i, ((totals o l i).1 * (a (e w i)).2.2 - (totals o l i).2.1 0 * (a (e w i)).1 - (totals o l i).2.1 1 * (a (e w i)).2.1) : ℝ) : ℂ))

theorem totFun_hat (h : 𝓢(Fin k → Vec3, ℂ)) (e : ∀ w, I.ι w ≃ Fin k) (w : I.W) (n : ℕ) (o : Fin n → I.ι w) (l : Fin n → Pt) : totFun h e w n o l = hat h fun j => facV o l ((e w).symm j) := by
  unfold totFun hat ee
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have h1 : ∑ i, ((totals o l i).1 * (a (e w i)).2.2 - (totals o l i).2.1 0 * (a (e w i)).1 - (totals o l i).2.1 1 * (a (e w i)).2.1) = ∑ j, mink (facV o l ((e w).symm j)) (a j) := by
    rw [← (e w).sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Equiv.symm_apply_apply, facV_totals]
    rfl
  simp only [h1]

theorem totFun_perm (h : 𝓢(Fin k → Vec3, ℂ)) (e : ∀ w, I.ι w ≃ Fin k) (w : I.W) (n : ℕ) (π : Equiv.Perm (Fin n)) (o : Fin n → I.ι w) (l : Fin n → Pt) : totFun h e w n (o ∘ π) (l ∘ π) = totFun h e w n o l := by
  have h1 : ∀ i, facV (o ∘ π) (l ∘ π) i = facV o l i := fun i => Finset.sum_equiv π (by simp) (by simp)
  rw [totFun_hat, totFun_hat]
  simp only [h1]

theorem sum_facV {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (o : Fin n → κ) (l : Fin n → Pt) : ∑ i, facV o l i = totV l := Finset.sum_fiberwise _ _ _

/-- In the room the symbol of `totals` is the function `G` of the total energy and momentum. -/
theorem totFun_room {P : CalcParam} {G : Vec3 → ℝ} {h : 𝓢(Fin k → Vec3, ℂ)} (hh : ∀ κ : Fin k → Vec3, (∀ j, ‖κ j‖ ≤ 4 * P.Y) → hat h κ = (G (∑ j, κ j) : ℂ)) (e : ∀ w, I.ι w ≃ Fin k) (w : I.W) (n : ℕ) (o : Fin n → I.ι w)
    (l : Fin n → Pt) (hl : Room P.m P.Y (1 / 6) l) : totFun h e w n o l = (G (totV l) : ℂ) := by
  have ha := hl.adm P.m_pos P.Y_large
  rw [totFun_hat, hh (fun j => facV o l ((e w).symm j)) fun j => norm_sum_ptV_le P.m_pos ha _, (e w).symm.sum_comp fun i => facV o l i, sum_facV]

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-! ### The exact operator on the components with `k` factors -/

theorem famOp_eq {k₀ k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ k₀) {I : Idx} (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)) (hI : ∀ w, Fintype.card (I.ι w) = k) (u : T.Fam I) (w : I.W) :
    famOp T I k₀ h u w = ∫ a : Fin k → Vec3, h k a • (HT.map fun i => T.U (a (((Fintype.equivFin (I.ι w)).trans (finCongr (hI w))) i))) (u w) := by
  change famOpC T I k₀ h w (u w) = _
  unfold famOpC
  rw [if_pos ⟨by rw [hI w]; exact hk1, by rw [hI w]; exact hk⟩]
  have key : ∀ (k' : ℕ) (e : I.ι w ≃ Fin k') (hk' : k' = k), multOp T e (h k') (u w) = ∫ a : Fin k → Vec3, h k a • (HT.map fun i => T.U (a ((e.trans (finCongr hk')) i))) (u w) := by
    intro k' e hk'
    subst hk'
    rfl
  exact key _ _ (hI w)

/-- The exponential error is smaller than the inverse of the scale. -/
theorem exp_small {c : ℝ} (hc : 0 < c) (a : ℝ) : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M ≥ M₀, Real.exp (-(c * M ^ (1 / 20 : ℝ))) ≤ M ^ (-a) := by
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20 * a) c hc).comp (tendsto_rpow_atTop (y := (1 / 20 : ℝ)) (by norm_num))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds one_pos))
  refine ⟨max 1 M₀, le_max_left _ _, fun M hM => ?_⟩
  have h3 := hM₀ M ((le_max_right _ _).trans hM)
  have hM0 : 0 < M := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hM)
  simp only [Function.comp_apply] at h3
  rw [← Real.rpow_mul hM0.le, show (1 / 20 : ℝ) * (20 * a) = a by ring, neg_mul] at h3
  have h4 : 0 < M ^ a := Real.rpow_pos_of_pos hM0 _
  rw [Real.rpow_neg hM0.le, ← one_div, le_div_iff₀ h4, mul_comm]
  exact h3.le

/-- **States with too many factors are negligible.** -/
theorem high_small (hm : P.m = T.m) {J : Idx} (hJ : ∀ j : J.W, maxF P < Fintype.card (J.ι j)) {c L Y' q : ℝ} {B : Reg J} {v : T.Fam J} (hv : IsState Em c L Y' q B v) (hY : Y' ≤ P.Y) :
    ‖v‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by
  obtain ⟨u, hu, hu'⟩ := hv.energy
  have hc : ∀ j, occC T J j = T.occ := fun j => by unfold occC; exact if_pos (by have := hJ j; omega)
  have h1 : ∀ j, occC T J j (v j) = v j := fun j => by rw [hc]; exact hv.occupied j
  have h2 : ∀ j, occC T J j (u j) = 0 := fun j => by
    rw [hc]
    by_contra hne
    have h3 := card_of_state (occ_idem (u j)) (energiesIn_comm stepH_pos.isSelfAdjoint stepH_occ (hu j)) hne
    have h4 : (Fintype.card (J.ι j) : ℝ) ≤ P.Y / P.m := by rw [le_div_iff₀ P.m_pos, hm]; linarith
    have h5 : Fintype.card (J.ι j) ≤ maxF P := by exact_mod_cast h4.trans (Nat.le_ceil _)
    exact absurd h5 (not_le.2 (hJ j))
  have h3 : v = occF T J (v - u) := lp.ext (funext fun j => by
    rw [map_sub]
    change v j = occC T J j (v j) - occC T J j (u j)
    rw [h1, h2, sub_zero])
  rw [h3]
  exact (norm_occF_le J _).trans hu'

/-- The statement of `value_total` for one family: the operator of the function `G` of the total energy and momentum is nearly `famOp h`. -/
def NearFam (𝒞 : Calculus Em P) (G : Vec3 → ℝ) (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)) (c C L : ℝ) (I : Idx) : Prop := ∀ (B : Reg I) (v : T.Fam I) (Y' q : ℝ), IsCell L B → Y' ≤ P.Y → IsState Em c L Y' q B v →
  ‖𝒞.op L B (Sym.diag fun _ _ _ l => (G (totV l) : ℂ)) v - famOp T I (maxF P) h v‖ ≤ C * q * L ^ (-(1 : ℝ))

/-- Components without factors: both operators are zero. -/
theorem value_zero (𝒞 : Calculus Em P) {G : Vec3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG0 : G 0 = 0) (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)) (c : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (J : Idx), (∀ w, Fintype.card (J.ι w) = 0) → NearFam 𝒞 G h c 0 L J := by
  obtain ⟨K, hK⟩ := isFun_tot P hG
  obtain ⟨L₄, h4⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  obtain ⟨L₇, h7⟩ := op_vanish 𝒞 K
  refine ⟨max 1 (max L₄ L₇), le_max_left _ _, fun L hL J hcard B v Y' q hB hY hv => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have b4 : L₄ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have b7 : L₇ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hsym : IsSym P K L 1 (Sym.diag (I := J) fun _ _ _ l => (G (totV l) : ℂ)) := (hK P.ε₀ L hL1).isSym le_rfl (by linarith) J
  have z0 : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Sym.diag (I := J) (fun _ _ _ l => (G (totV l) : ℂ)) w z n o t l = 0 := fun w z n o t l _ => by
    by_contra h0
    haveI : IsEmpty (J.ι w) := Fintype.card_eq_zero_iff.1 (hcard w)
    haveI : IsEmpty (Fin n) := Function.isEmpty o
    have h8 : totV l = 0 := by unfold totV; exact Finset.sum_of_isEmpty _
    refine h0 ?_
    unfold Sym.diag
    split_ifs
    · change ((G (totV l) : ℝ) : ℂ) = 0
      rw [h8, hG0, Complex.ofReal_zero]
    · rfl
    · rfl
  have z1 := h7 L b7 B _ 1 hsym hB (h4 L b4 _ _ _ hB) z0
  have z2 : famOp T J (maxF P) h v = 0 := lp.ext (funext fun w => by
    change famOpC T J (maxF P) h w (v w) = 0
    unfold famOpC
    rw [if_neg fun h1 => by have := hcard w; omega]
    rfl)
  rw [z1, z2, sub_zero, zero_mul, zero_mul]
  exact norm_zero.le

/-- Components with exactly `k` factors: the field `totals` of the calculus. -/
theorem value_card (𝒞 : Calculus Em P) {G : Vec3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {h : ∀ k, 𝓢(Fin k → Vec3, ℂ)}
    (hh : ∀ k, ∀ κ : Fin k → Vec3, (∀ j, ‖κ j‖ ≤ 4 * P.Y) → hat (h k) κ = (G (∑ j, κ j) : ℂ)) {c : ℝ} (hc : 0 < c) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ maxF P) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (J : Idx), (∀ w, Fintype.card (J.ι w) = k) → NearFam 𝒞 G h c C L J := by
  obtain ⟨K, hK⟩ := isFun_tot P hG
  obtain ⟨C₁, L₁, hC₁⟩ := 𝒞.totals k (h k) c hc 1
  obtain ⟨L₂, h2⟩ := op_congr 𝒞 K
  obtain ⟨L₄, h4⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨|C₁|, max (max 1 L₁) (max L₂ L₄), abs_nonneg _, (le_max_left _ _).trans (le_max_left _ _), fun L hL J hcard B v Y' q hB hY hv => ?_⟩
  have hL1 : 1 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have b1 : L₁ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have b2 : L₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have b4 : L₄ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have hsym : IsSym P K L 1 (Sym.diag (I := J) fun _ _ _ l => (G (totV l) : ℂ)) := (hK P.ε₀ L hL1).isSym le_rfl hL0 J
  let e : ∀ w, J.ι w ≃ Fin k := fun w => (Fintype.equivFin (J.ι w)).trans (finCongr (hcard w))
  have he : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Sym.diag (I := J) (totFun (h k) e) w z n o t l = Sym.diag (I := J) (fun _ _ _ l => (G (totV l) : ℂ)) w z n o t l :=
    fun w z n o t l hl => diag_congr fun _ => totFun_room (hh k) e w n o l hl
  have hdiag := h2 L b2 B _ _ 1 hsym (hsym.congr_room he (diag_perm fun w n π o l => totFun_perm _ _ w n π o l) diag_occ) hB (h4 L b4 _ _ _ hB) he
  have key := hC₁ L b1 J e (famOp T J (maxF P) h) B v Y' q (fun u w => famOp_eq hk1 hk h hcard u w) hB hY hv
  rw [← hdiag]
  refine le_trans key ?_
  rw [Nat.cast_one]
  have hinv : 0 ≤ L ^ (-(1 : ℝ)) := Real.rpow_nonneg hL0.le _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hq) hinv

/-- Components with too many factors: the state is negligible there. -/
theorem value_high (𝒞 : Calculus Em P) (hm : P.m = T.m) {G : Vec3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)) {c : ℝ} (hc : 0 < c) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (J : Idx), (∀ w, maxF P < Fintype.card (J.ι w)) → NearFam 𝒞 G h c C L J := by
  obtain ⟨K, hK⟩ := isFun_tot P hG
  obtain ⟨L₄, h4⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  obtain ⟨C₅, L₅, h5⟩ := 𝒞.norm_le K
  obtain ⟨L₆, h61, h6⟩ := exp_small hc 1
  refine ⟨|K 0| + |C₅|, max L₆ (max L₄ L₅), by positivity, h61.trans (le_max_left _ _), fun L hL J hJ B v Y' q hB hY hv => ?_⟩
  have b6 : L₆ ≤ L := (le_max_left _ _).trans hL
  have b4 : L₄ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have b5 : L₅ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL1 : 1 ≤ L := h61.trans b6
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have hsym : IsSym P K L 1 (Sym.diag (I := J) fun _ _ _ l => (G (totV l) : ℂ)) := (hK P.ε₀ L hL1).isSym le_rfl hL0 J
  have h0 : famOp T J (maxF P) h v = 0 := lp.ext (funext fun w => by
    change famOpC T J (maxF P) h w (v w) = 0
    unfold famOpC
    rw [if_neg fun h1 => absurd h1.2 (not_le.2 (hJ w))]
    rfl)
  rw [h0, sub_zero]
  have n1 := h5 L b5 J J _ 1 _ B hsym hB (h4 L b4 _ _ _ hB) hsym.supLE
  have n2 := (high_small hm hJ hv hY).trans (mul_le_mul_of_nonneg_left (h6 L b6) hq)
  have n3 : L ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith [P.δ_pos])
  have n4 : C₅ * 1 * L ^ (-(P.δ / 4)) ≤ |C₅| := by
    calc _ ≤ |C₅| * L ^ (-(P.δ / 4)) := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hL0.le _)
      _ ≤ |C₅| * 1 := by gcongr
      _ = _ := mul_one _
  have n5 : ‖𝒞.op L B (Sym.diag (I := J) fun _ _ _ l => (G (totV l) : ℂ))‖ ≤ |K 0| + |C₅| := by rw [mul_one] at n1; linarith
  calc _ ≤ (|K 0| + |C₅|) * (q * L ^ (-(1 : ℝ))) := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul n5 n2 (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- Both operators commute with the restriction to a part of the components. -/
theorem value_restr (𝒞 : Calculus Em P) {G : Vec3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I), IsCell L B → ∀ (p : I.W → Prop) (v : T.Fam I) (v' : T.Fam (subI I p)), (∀ w, v' w = v w.1) → ∀ w,
    (𝒞.op L (I := subI I p) (J := subI I p) (fun w => B w.1) (Sym.diag fun _ _ _ l => (G (totV l) : ℂ)) v' - famOp T (subI I p) (maxF P) h v') w = (𝒞.op L B (Sym.diag fun _ _ _ l => (G (totV l) : ℂ)) v - famOp T I (maxF P) h v) w.1 := by
  obtain ⟨K, hK⟩ := isFun_tot P hG
  obtain ⟨L₃, h3⟩ := op_component 𝒞 K
  obtain ⟨L₄, h4⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨max 1 (max L₃ L₄), le_max_left _ _, fun L hL I B hB p v v' hv' w => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have b3 : L₃ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have b4 : L₄ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hsym : ∀ I : Idx, IsSym P K L 1 (Sym.diag (I := I) fun _ _ _ l => (G (totV l) : ℂ)) := fun I => (hK P.ε₀ L hL1).isSym le_rfl (by linarith) I
  have hB' : IsCell (I := subI I p) L (fun w => B w.1) := fun w => hB w.1
  have e1 : 𝒞.op L (I := subI I p) (J := subI I p) (fun w => B w.1) (Sym.diag fun _ _ _ l => (G (totV l) : ℂ)) v' w = 𝒞.op L B (Sym.diag fun _ _ _ l => (G (totV l) : ℂ)) v w.1 := by
    rw [h3 L b3 (I := subI I p) (fun w => B w.1) _ 1 (hsym _) hB' (h4 L b4 _ _ _ hB') v' w, h3 L b3 B _ 1 (hsym _) hB (h4 L b4 _ _ _ hB) v w.1, hv' w]
  have e2 : famOp T (subI I p) (maxF P) h v' w = famOp T I (maxF P) h v w.1 := by
    change famOpC T (subI I p) (maxF P) h w (v' w) = famOpC T I (maxF P) h w.1 (v w.1)
    rw [hv' w]
    rfl
  exact congrArg₂ (· - ·) e1 e2

/-- **The operator of a function of the total energy and momentum** is on states nearly the exact operator. -/
theorem value_total (𝒞 : Calculus Em P) (hm : P.m = T.m) {G : Vec3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG0 : G 0 = 0) {h : ∀ k, 𝓢(Fin k → Vec3, ℂ)}
    (hh : ∀ k, ∀ κ : Fin k → Vec3, (∀ j, ‖κ j‖ ≤ 4 * P.Y) → hat (h k) κ = (G (∑ j, κ j) : ℂ)) {c : ℝ} (hc : 0 < c) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), IsCell L B → Y' ≤ P.Y → IsState Em c L Y' q B v →
      ‖𝒞.op L B (Sym.diag fun _ _ _ l => (G (totV l) : ℂ)) v - famOp T I (maxF P) h v‖ ≤ C * q * L ^ (-(1 : ℝ)) := by
  have hall : ∀ k, ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧ (k ≤ maxF P → ∀ L ≥ L₀, ∀ (J : Idx), (∀ w, Fintype.card (J.ι w) = k) → NearFam 𝒞 G h c C L J) := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · obtain ⟨L₀, h1, h2⟩ := value_zero 𝒞 hG hG0 h c
      exact ⟨0, L₀, le_rfl, h1, fun _ => h2⟩
    · by_cases hk : k ≤ maxF P
      · obtain ⟨C, L₀, h0, h1, h2⟩ := value_card 𝒞 hG hh hc hk1 hk
        exact ⟨C, L₀, h0, h1, fun _ => h2⟩
      · exact ⟨0, 1, le_rfl, le_rfl, fun h => absurd h hk⟩
  choose C₁ L₁ hC₁ hL₁ h1 using hall
  obtain ⟨C₂, L₂, hC₂, hL₂, h2⟩ := value_high 𝒞 hm hG h hc
  obtain ⟨L₃, hL₃, h3⟩ := value_restr 𝒞 hG h
  let D₁ : ℝ := ∑ k ∈ Finset.range (maxF P + 1), C₁ k
  let Λ₁ : ℝ := ∑ k ∈ Finset.range (maxF P + 1), L₁ k
  have hD₁ : 0 ≤ D₁ := Finset.sum_nonneg fun k _ => hC₁ k
  refine ⟨(maxF P + 2) * (D₁ + C₂), max Λ₁ (max L₂ L₃), by positivity, hL₂.trans ((le_max_left _ _).trans (le_max_right _ _)), fun L hL I B v Y' q hB hY hv => ?_⟩
  have b1 : Λ₁ ≤ L := (le_max_left _ _).trans hL
  have b2 : L₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have b3 : L₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have hinv : 0 ≤ L ^ (-(1 : ℝ)) := Real.rpow_nonneg hL0.le _
  have hle : ∀ d : ℝ, d ≤ D₁ + C₂ → d * q * L ^ (-(1 : ℝ)) ≤ (D₁ + C₂) * q * L ^ (-(1 : ℝ)) := fun d hd => by gcongr
  have e0 : (maxF P + 2) * (D₁ + C₂) * q * L ^ (-(1 : ℝ)) = (maxF P + 2) * ((D₁ + C₂) * q * L ^ (-(1 : ℝ))) := by ring
  rw [e0]
  refine norm_le_of_restr (maxF P) (by positivity) (fun k hk => ?_) ?_
  · obtain ⟨v', hv'⟩ := exists_restr (fun w : I.W => Fintype.card (I.ι w) = k) v
    have hk2 : C₁ k ≤ D₁ := Finset.single_le_sum (f := C₁) (fun k _ => hC₁ k) (Finset.mem_range.2 (by omega))
    have hk3 : L₁ k ≤ Λ₁ := Finset.single_le_sum (f := L₁) (fun k _ => zero_le_one.trans (hL₁ k)) (Finset.mem_range.2 (by omega))
    exact ⟨_, h3 L b3 I B hB _ v v' hv', (h1 k hk L (hk3.trans b1) (subI I fun w => Fintype.card (I.ι w) = k) (fun w => w.2) (fun w => B w.1) v' Y' q (fun w => hB w.1) hY (IsState.restr hv hv')).trans (hle _ (by linarith))⟩
  · obtain ⟨v', hv'⟩ := exists_restr (fun w : I.W => maxF P < Fintype.card (I.ι w)) v
    exact ⟨_, h3 L b3 I B hB _ v v' hv', (h2 L b2 (subI I fun w => maxF P < Fintype.card (I.ι w)) (fun w => w.2) (fun w => B w.1) v' Y' q (fun w => hB w.1) hY (IsState.restr hv hv')).trans (hle _ (by linarith))⟩

end

end IsingCompleteness.Fin6
