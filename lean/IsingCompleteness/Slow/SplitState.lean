-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitFlow

/-!
# States on larger regions, cells, and the general facts about symbols that the splitting maps use
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Growth of the scales -/

/-- A multiple of the scale is much smaller than the radius of the cells. -/
theorem exists_scale_le_exp (K : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, K * L ≤ Real.exp (L ^ (1 / 100 : ℝ)) := by
  have h1 : Tendsto (fun L : ℝ => L ^ (1 / 100 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 100).comp h1).const_mul |K|
  rw [mul_zero] at h2
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds one_pos))
  refine ⟨max L₀ 1, le_max_right _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have h3 := hL₀ L ((le_max_left _ _).trans hL)
  simp only [Function.comp_apply] at h3
  have h4 : (L ^ (1 / 100 : ℝ)) ^ (100 : ℕ) = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [h4, Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, div_lt_one (Real.exp_pos _)] at h3
  exact (mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)).trans h3.le

/-- Half of the rate absorbs every constant. -/
theorem exists_absorb (K c : ℝ) (hc : 0 < c) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, K * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) := by
  have h1 : Tendsto (fun L : ℝ => Real.exp (c / 2 * L ^ (1 / 20 : ℝ))) atTop atTop := Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by positivity))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (h1.eventually (eventually_ge_atTop K))
  refine ⟨max L₀ 1, le_max_right _ _, fun L hL => ?_⟩
  have h2 : Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) = Real.exp (c / 2 * L ^ (1 / 20 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by rw [← Real.exp_add]; ring_nf
  rw [h2]
  exact mul_le_mul_of_nonneg_right (hL₀ L ((le_max_left _ _).trans hL)) (Real.exp_pos _).le

/-! ### States -/

section
variable {S : ScalingSequence} {ω : Ultrafilter ℕ}

/-- The part outside of a region decreases with the region. -/
theorem norm_sub_KE_le {ι : Type} [Fintype ι] {B B' : Set (ι × Plane)} (h : B ⊆ B') (x : S.KK ω ι) : ‖x - S.KE ω B' x‖ ≤ ‖x - S.KE ω B x‖ := by
  have hb : ∀ A : Set (ι × Plane), Ultra.OpBdd fun k => S.EB k A := fun A => ⟨1, fun k => norm_EB_le S k A⟩
  have h1 : S.KE ω B' (S.KE ω B x) = S.KE ω B x := by
    have h2 : (S.KE ω B').comp (S.KE ω B) = S.KE ω B := by
      unfold ScalingSequence.KE
      rw [Ultra.map_comp _ _ (hb B') (hb B)]
      congr 1
      funext k
      exact (EB_comp_of_subset S k B B' h).2
    exact DFunLike.congr_fun h2 x
  have h3 : ‖ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω B'‖ ≤ 1 := by
    have h4 : ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω B' = Ultra.map ω fun k => ContinuousLinearMap.id ℂ (S.L2 ι k) - S.EB k B' := by
      rw [Ultra.map_sub _ _ Ultra.opBdd_id (hb B'), Ultra.map_id]
      rfl
    rw [h4]
    refine Ultra.norm_map_le _ (Ultra.opBdd_id.sub (hb B')) 1 (Eventually.of_forall fun k => ?_)
    have h5 : IsStarProjection (S.EB k B') := ⟨(EB_comp_of_subset S k B' B' subset_rfl).1, EB_isSelfAdjoint S k B'⟩
    exact h5.one_sub.norm_le
  have h6 : x - S.KE ω B' x = (ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω B') (x - S.KE ω B x) := by
    rw [_root_.sub_apply, map_sub, map_sub, h1]
    simp
  rw [h6]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h3)

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

/-- A state on larger regions, with another size and another rate. -/
theorem IsState.widen {I : Idx} {c L Y' q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y' q B v) {c' q' : ℝ} {B' : Reg I} (hB : ∀ w, B w ⊆ B' w) (hn : ‖v‖ ≤ q')
    (he : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q' * Real.exp (-(c' * L ^ (1 / 20 : ℝ)))) : IsState Em c' L Y' q' B' v := by
  have h1 : ∀ w, ‖Em.emb _ (v w) - S.KE ω (B' w) (Em.emb _ (v w))‖ ^ 2 ≤ ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2 := fun w => pow_le_pow_left₀ (norm_nonneg _) (norm_sub_KE_le (hB w) _) 2
  have h2 : Summable fun w => ‖Em.emb _ (v w) - S.KE ω (B' w) (Em.emb _ (v w))‖ ^ 2 := Summable.of_nonneg_of_le (fun w => sq_nonneg _) h1 h.summable
  obtain ⟨u, hu, hu'⟩ := h.energy
  refine ⟨h.occupied, ⟨u, hu, hu'.trans he⟩, hn, h2, ?_⟩
  refine ((h2.tsum_le_tsum h1 h.summable).trans h.tail).trans (pow_le_pow_left₀ ?_ he 2)
  exact mul_nonneg ((norm_nonneg v).trans h.norm) (Real.exp_pos _).le

theorem norm_famMap_le {I : Idx} (A : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) (hA : ∀ w x, ‖A w x‖ ≤ ‖x‖) (v : T.Fam I) : ‖famMap T A v‖ ≤ ‖v‖ := by
  unfold famMap
  split_ifs with h
  · have hp : 0 < (2 : ENNReal).toReal := by norm_num
    refine lp.norm_le_of_tsum_le hp (norm_nonneg v) ?_
    rw [← (lp.hasSum_norm hp v).tsum_eq]
    have h1 : ∀ w, ‖h.choose v w‖ ^ (2 : ENNReal).toReal ≤ ‖v w‖ ^ (2 : ENNReal).toReal := fun w => by
      rw [h.choose_spec v w]
      exact Real.rpow_le_rpow (norm_nonneg _) (hA w _) hp.le
    exact (lp.hasSum_norm hp (h.choose v)).summable.tsum_le_tsum h1 (lp.hasSum_norm hp v).summable
  · simp

/-- The time evolution of a family does not increase norms. -/
theorem norm_evolF_le (I : Idx) (τ : ℝ) (v : T.Fam I) : ‖T.evolF I τ v‖ ≤ ‖v‖ :=
  norm_famMap_le _ (fun _ x => (HT.norm_map_of_isometry _ (fun _ y => T.U_norm _ y) x).le) v

theorem IsCell.mono {I : Idx} {L : ℝ} {B B' : Reg I} (h : IsCell L B') (hB : ∀ w, B w ⊆ B' w) : IsCell L B := fun w => by
  obtain ⟨z, hz⟩ := h w
  exact ⟨z, (hB w).trans hz⟩

end

/-! ### General facts about symbols -/

section
variable {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} {I J : Idx}

theorem symDeriv_zero {n : ℕ} (L : ℝ) (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : symDeriv L 0 F l = ‖F l‖ := by
  have h0 : movePts L l 0 = l := by funext c; simp [movePts]
  simp [symDeriv, h0]

/-- **Schur's test** for the matrix of a symbol. -/
theorem IsSym.supLE {Ψ : Sym I J} (h : IsSym P K L A Ψ) : Ψ.SupLE P (|K 0| * A) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.amp, fun n l hl X X' a => ?_⟩
  set s := |K 0| * A with hs
  have hs0 : 0 ≤ s := mul_nonneg (abs_nonneg _) h.amp
  have hK : K 0 * A * L ^ (P.δ * (0 : ℕ)) ≤ s := by
    rw [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) h.amp
  have hrow : ∀ w (o : Fin n → I.ι w), ∑ z ∈ X', ∑ t, ‖Ψ w z n o t l‖ ≤ s := fun w o => by
    have := (h.row 0 w n o l hl X').trans hK
    simpa only [symDeriv_zero] using this
  have hcol : ∀ z (t : Fin n → J.ι z), ∑ w ∈ X, ∑ o, ‖Ψ w z n o t l‖ ≤ s := fun z t => by
    have := (h.col 0 z n t l hl X).trans hK
    simpa only [symDeriv_zero] using this
  have h1 : ∀ z (t : Fin n → J.ι z), ‖∑ w ∈ X, ∑ o, Ψ w z n o t l * a w o‖ ^ 2 ≤ s * ∑ w ∈ X, ∑ o, ‖Ψ w z n o t l‖ * ‖a w o‖ ^ 2 := fun z t => by
    have h2 : ‖∑ w ∈ X, ∑ o, Ψ w z n o t l * a w o‖ ≤ ∑ w ∈ X, ∑ o, Real.sqrt ‖Ψ w z n o t l‖ * (Real.sqrt ‖Ψ w z n o t l‖ * ‖a w o‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => le_of_eq ?_))
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have h3 : (∑ w ∈ X, ∑ o, Real.sqrt ‖Ψ w z n o t l‖ * (Real.sqrt ‖Ψ w z n o t l‖ * ‖a w o‖)) ^ 2 ≤ (∑ w ∈ X, ∑ o, Real.sqrt ‖Ψ w z n o t l‖ ^ 2) * ∑ w ∈ X, ∑ o, (Real.sqrt ‖Ψ w z n o t l‖ * ‖a w o‖) ^ 2 := by
      simp only [Finset.sum_sigma']
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    simp only [mul_pow, Real.sq_sqrt (norm_nonneg _)] at h3
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (h3.trans (mul_le_mul_of_nonneg_right (hcol z t) ?_))
    exact Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun o _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => h1 z t).trans ?_
  simp only [← Finset.mul_sum]
  rw [sq s, mul_assoc s s]
  refine mul_le_mul_of_nonneg_left ?_ hs0
  rw [sum_swap4 X' X fun z t w o => ‖Ψ w z n o t l‖ * ‖a w o‖ ^ 2]
  simp only [← Finset.sum_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_right (hrow w o) (sq_nonneg _)

/-- Smoothness in the shifted variables. -/
theorem contDiffAt_comp_movePts {n : ℕ} {F : (Fin n → Pt) → ℂ} {l : Fin n → Pt} (hF : ContDiffAt ℝ (⊤ : ℕ∞) F l) (L : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => F (movePts L l u)) 0 := by
  have h0 : movePts L l 0 = l := by funext c; simp [movePts]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (movePts L l) := by unfold movePts; fun_prop
  exact ContDiffAt.comp (g := F) (f := movePts L l) 0 (by rw [h0]; exact hF) h1.contDiffAt

theorem sum_swap3 {α : Type} {γ : α → Type} [∀ a, Fintype (γ a)] (X : Finset α) (R : Finset ℕ) (b : ℕ → ℝ) (g : ∀ a, γ a → ℕ → ℝ) :
    ∑ a ∈ X, ∑ c, ∑ i ∈ R, b i * g a c i = ∑ i ∈ R, b i * ∑ a ∈ X, ∑ c, g a c i := by
  simp only [Finset.mul_sum]
  calc ∑ a ∈ X, ∑ c, ∑ i ∈ R, b i * g a c i = ∑ a ∈ X, ∑ i ∈ R, ∑ c, b i * g a c i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The product rule. -/
theorem symDeriv_mul_le {n : ℕ} {F G : (Fin n → Pt) → ℂ} {l : Fin n → Pt} (hF : ContDiffAt ℝ (⊤ : ℕ∞) F l) (hG : ContDiffAt ℝ (⊤ : ℕ∞) G l) (L : ℝ) (N : ℕ) :
    symDeriv L N (fun l => F l * G l) l ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * symDeriv L i F l * symDeriv L (N - i) G l :=
  ((show DB (fun N => symDeriv L N F l) (fun u => F (movePts L l u)) 0 from ⟨contDiffAt_comp_movePts hF L, fun _ => le_rfl⟩).mul
    (show DB (fun N => symDeriv L N G l) (fun u => G (movePts L l u)) 0 from ⟨contDiffAt_comp_movePts hG L, fun _ => le_rfl⟩)).2 N

/-- **The product of a function that does not see the factors and a symbol** is a symbol. -/
theorem IsSym.diag_comp {K₂ : ℕ → ℝ} {Ψ : Sym I J} (h : IsSym P K₂ L 1 Ψ) {g : ∀ n, (Fin n → Pt) → ℂ} (hA : 0 ≤ A) (hperm : ∀ n (π : Equiv.Perm (Fin n)) l, g n (l ∘ π) = g n l)
    (hsmooth : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) {l | Room P.m P.Y (1 / 6) l}) (hbound : ∀ N n l, Room P.m P.Y (1 / 6) l → symDeriv L N (g n) l ≤ K N * A * L ^ (P.δ * N))
    (hmerge : ∀ n n' (π : Fin n → Fin n') l l', Function.Surjective π → MergedPts π l l' → Room P.m P.Y (1 / 6) l → (∀ i j, π i = π j → ‖(l i).2.2 - (l j).2.2‖ ≤ P.ε₀ * L) → g n l = g n' l') :
    IsSym P (mulB (fun N => |K N|) fun N => |K₂ N|) L A ((Sym.diag fun _ n _ l => g n l).comp Ψ) := by
  have hL := h.scale_pos
  have e : (Sym.diag fun _ n _ l => g n l).comp Ψ = fun w z n o t l => g n l * Ψ w z n o t l := by
    funext w z n o t l
    exact IsingCompleteness.diag_comp g Ψ w z o t l fun h0 => (h.occupied _ _ _ _ _ _ h0).2
  rw [e]
  have hg : ∀ n l, Room P.m P.Y (1 / 6) l → ContDiffAt ℝ (⊤ : ℕ∞) (g n) l := fun n l hl => (hsmooth n).contDiffAt ((isOpen_room _ _ _).mem_nhds hl)
  have hΨ : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → ContDiffAt ℝ (⊤ : ℕ∞) (Ψ w z n o t) l := fun w z n o t l hl => (h.smooth w z n o t).contDiffAt ((isOpen_room _ _ _).mem_nhds hl)
  have key : ∀ (N n : ℕ) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → ∀ (D : ℕ → ℝ), (∀ i, D i ≤ K₂ i * 1 * L ^ (P.δ * i)) → (∀ i, 0 ≤ D i) →
      ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * symDeriv L i (g n) l * D (N - i) ≤ mulB (fun N => |K N|) (fun N => |K₂ N|) N * A * L ^ (P.δ * N) := fun N n l hl D hD hD0 => by
    unfold mulB
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 : symDeriv L i (g n) l ≤ |K i| * A * L ^ (P.δ * i) := (hbound i n l hl).trans (by gcongr; exact le_abs_self _)
    have h2 : D (N - i) ≤ |K₂ (N - i)| * L ^ (P.δ * (N - i : ℕ)) := (hD (N - i)).trans (by rw [mul_one]; gcongr; exact le_abs_self _)
    have h3 : L ^ (P.δ * N) = L ^ (P.δ * i) * L ^ (P.δ * (N - i : ℕ)) := by
      rw [← Real.rpow_add hL, ← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    have h4 : 0 ≤ symDeriv L i (g n) l := symDeriv_nonneg _ _ _ _
    calc _ ≤ (N.choose i : ℝ) * (|K i| * A * L ^ (P.δ * i)) * (|K₂ (N - i)| * L ^ (P.δ * (N - i : ℕ))) := by gcongr; exact hD0 _
      _ = _ := by rw [h3]; ring
  refine ⟨hL, hA, fun w z n π o t l => by rw [hperm, h.perm], fun w z n o t l hl => ((hg n l hl).mul (hΨ w z n o t l hl)).contDiffWithinAt, ?_, ?_, ?_, ?_, ?_⟩
  · intro N w n o l hl s
    refine le_trans ?_ (key N n l hl (fun i => ∑ z ∈ s, ∑ t, symDeriv L i (Ψ w z n o t) l) (fun i => h.row i w n o l hl s) fun i => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun t _ => symDeriv_nonneg _ _ _ _)
    refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => symDeriv_mul_le (hg n l hl) (hΨ w z n o t l hl) L N).trans (le_of_eq ?_)
    exact sum_swap3 s (Finset.range (N + 1)) (fun i => (N.choose i : ℝ) * symDeriv L i (g n) l) fun z t i => symDeriv L (N - i) (Ψ w z n o t) l
  · intro N z n t l hl s
    refine le_trans ?_ (key N n l hl (fun i => ∑ w ∈ s, ∑ o, symDeriv L i (Ψ w z n o t) l) (fun i => h.col i z n t l hl s) fun i => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun t _ => symDeriv_nonneg _ _ _ _)
    refine (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => symDeriv_mul_le (hg n l hl) (hΨ w z n o t l hl) L N).trans (le_of_eq ?_)
    exact sum_swap3 s (Finset.range (N + 1)) (fun i => (N.choose i : ℝ) * symDeriv L i (g n) l) fun w o i => symDeriv L (N - i) (Ψ w z n o t) l
  · intro w z n n' π o t l l' hπ hM hl hd
    rw [hmerge n n' π l l' hπ hM hl fun i j e => hd i j e, h.merge w z n n' π o t l l' hπ hM hl hd]
  · exact fun w z n o t l h0 => h.occupied w z n o t l (right_ne_zero_of_mul h0)
  · exact fun w z n o t l hl h0 => h.sep w z n o t l hl (right_ne_zero_of_mul h0)

end

end IsingCompleteness
