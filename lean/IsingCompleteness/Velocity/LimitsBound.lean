-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsGraf
public import IsingCompleteness.Velocity.LimitsConv

/-!
# Norms by the supremum, cutoffs near the identity, and symbols with positions multiplied by `a`

The norm in terms of the supremum and the identity are taken from the properties of the calculus.
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} (𝒞 : Calculus Em P)

/-- **Norms in terms of the supremum of the entries.** -/
theorem opt_sup (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (K : ℕ → ℝ) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (E A b : ℝ) (Λ : Sym (Idx.single ι) (Idx.single κ)), SB P K E P.ε₀ P.ε₂ A Λ → 0 ≤ b →
    (∀ n o u, ∀ l ∈ RS P n, ‖Λ () () n o u l‖ ≤ b) → ‖opt 𝒞 t Λ‖ ≤ (labels P ι + labels P κ) * b + C * A * t ^ (-(P.δ / 4)) := by
  obtain ⟨M, hM1, hM⟩ := SB.isSym (I := Idx.single ι) (J := Idx.single κ) P
  obtain ⟨C, L₀, hC⟩ := 𝒞.norm_le fun N => M * K N
  obtain ⟨t₀, ht₀, ht⟩ := ev_all ((good_times P 𝒞.r₀ 𝒞.r₀_pos.le 0).and (eventually_ge_atTop L₀))
  refine ⟨|C|, t₀, abs_nonneg C, ht₀, fun t h1 E A b Λ h hb0 hb => ?_⟩
  obtain ⟨⟨h3, -, -, hcell, htame⟩, h5⟩ := ht t h1
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have h6 := (hM K E _ _ A Λ h le_rfl le_rfl t t h3 le_rfl).1
  have hD : 0 ≤ (labels P ι + labels P κ) * b := mul_nonneg (by linarith [labels_one P ι, labels_one P κ]) hb0
  have hsup : (Λ.scaled t).SupLE P ((labels P ι + labels P κ) * b) := by
    refine ⟨hD, fun n l hl X X' a => ?_⟩
    have hcι : (Fintype.card (Fin n → ι) : ℝ) ≤ labels P ι := card_labels (rs_card' hl)
    have hcκ : (Fintype.card (Fin n → κ) : ℝ) ≤ labels P κ := card_labels (rs_card' hl)
    have hX : ∀ {κ' : Type} [Fintype κ'] [DecidableEq κ'] (Z : Finset (Idx.single κ').W), Z.card ≤ 1 := fun Z => Finset.card_le_one.2 fun _ _ _ _ => rfl
    have hent : ∀ (w : (Idx.single ι).W) (z : (Idx.single κ).W) (o : Fin n → ι) (u : Fin n → κ), ‖Λ.scaled t w z n o u l‖ ≤ b := fun w z o u => hb n o u (scl t l) (scl_mem_iff.2 hl)
    have hsum : ∀ {κ' : Type} [Fintype κ'] [DecidableEq κ'] (Z : Finset (Idx.single κ').W) (g : (Idx.single κ').W → (Fin n → κ') → ℝ), (∀ z u, g z u ≤ b) → (Fintype.card (Fin n → κ') : ℝ) ≤ labels P κ' →
        ∑ z ∈ Z, ∑ u, g z u ≤ labels P κ' * b := fun {κ'} _ _ Z g hg hc => by
      have e1 : ∀ z ∈ Z, ∑ u, g z u ≤ labels P κ' * b := fun z _ => by
        refine (Finset.sum_le_card_nsmul Finset.univ _ b fun u _ => hg z u).trans ?_
        rw [nsmul_eq_mul, Finset.card_univ]
        exact mul_le_mul_of_nonneg_right hc hb0
      refine (Finset.sum_le_card_nsmul Z _ _ e1).trans ?_
      rw [nsmul_eq_mul]
      have e2 : (Z.card : ℝ) ≤ 1 := by exact_mod_cast hX Z
      exact mul_le_of_le_one_left (mul_nonneg (by linarith [labels_one P κ']) hb0) e2
    have key := schur (X.sigma fun w => (Finset.univ : Finset (Fin n → (Idx.single ι).ι w))) (X'.sigma fun z => (Finset.univ : Finset (Fin n → (Idx.single κ).ι z))) (fun x z => Λ.scaled t x.1 z.1 n x.2 z.2 l) (fun x => a x.1 x.2)
      hD (fun z hz => ?_) (fun x hx => ?_)
    · simpa only [Finset.sum_sigma] using key
    · rw [Finset.sum_sigma]
      refine (hsum X (fun w o => ‖Λ.scaled t w z.1 n o z.2 l‖) (fun w o => hent w z.1 o z.2) hcι).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith [labels_one P κ]) hb0
    · rw [Finset.sum_sigma]
      refine (hsum X' (fun z u => ‖Λ.scaled t x.1 z n x.2 u l‖) (fun z u => hent x.1 z x.2 u) hcκ).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith [labels_one P ι]) hb0
  have h7 := hC t h5 _ _ _ A _ (wide P t _) h6 (hcell _ _ (inBall_wide ht0 _)) (htame _ _ _ _ (inBall_wide ht0 _)) hsup
  refine h7.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) h.amp) (Real.rpow_nonneg ht0 _)

/-- The constant one minus a function, at the time `t`. -/
theorem one_sub_isFun {χ : ∀ n, (Fin n → Pt) → ℝ} {K : ℕ → ℝ} {E : ℝ} (hχ : FB P K E P.ε₀ χ) {t : ℝ} (ht : 1 ≤ t) : IsFun P (fun N => K N + 1) P.ε₀ t 1 (fun n l => 1 + -((χ n (scl t l) : ℝ) : ℂ)) := by
  have ht0 : 0 < t := by linarith
  have hsm : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fun l => (1 : ℂ) + -((χ n l : ℝ) : ℂ)) (RS P n) := fun n => contDiffOn_const.add (Complex.ofRealCLM.contDiff.comp_contDiffOn (hχ.smooth n)).neg
  refine ⟨zero_le_one, fun n π l => ?_, fun n => ?_, fun N n l hl => ?_, fun n n' π l l' hπ hm hl hd => ?_⟩
  · have : scl t (l ∘ π) = scl t l ∘ π := rfl
    rw [this, hχ.perm]
  · have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun l : Fin n → Pt => scl t l) := (sclD t⁻¹ n).contDiff
    exact (hsm n).comp h1.contDiffOn fun l hl => hl
  · have h1 := symDeriv_scaled (hsm n) ht0.le ht0 le_rfl N hl
    refine h1.trans ?_
    have hl' := scl_mem_iff (t := t).2 hl
    have h2 : ‖iteratedFDeriv ℝ N (fun l => (1 : ℂ) + -((χ n l : ℝ) : ℂ)) (scl t l)‖ ≤ K N + 1 := by
      have hc : ContDiffAt ℝ N (fun l => ((χ n l : ℝ) : ℂ)) (scl t l) := ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hχ.smooth n)).contDiffAt (rs_open.mem_nhds hl')).of_le (nat_le_infty N)
      have e1 : (fun l : Fin n → Pt => (1 : ℂ) + -((χ n l : ℝ) : ℂ)) = fun l => (1 : ℂ) - ((χ n l : ℝ) : ℂ) := funext fun l => by ring
      rw [e1, fun_iteratedFDeriv_sub_apply contDiffAt_const hc]
      refine (norm_sub_le _ _).trans ?_
      have e2 : ‖iteratedFDeriv ℝ N (fun _ : Fin n → Pt => (1 : ℂ)) (scl t l)‖ ≤ 1 := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        · rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.pos_iff_ne_zero.1 hN) (1 : ℂ)]
          simp
      have e3 := (Complex.ofRealLI.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (((hχ.smooth n).contDiffAt (rs_open.mem_nhds hl')).of_le (nat_le_infty N)) le_rfl).trans_le (hχ.bound N n _ hl')
      linarith [show ‖iteratedFDeriv ℝ N (fun l => ((χ n l : ℝ) : ℂ)) (scl t l)‖ ≤ K N from e3]
    have h3 : 1 ≤ t ^ (P.δ * N) := Real.one_le_rpow ht (mul_nonneg P.δ_pos.le (Nat.cast_nonneg N))
    have h4 : 0 ≤ K N + 1 := by linarith [hχ.pos N]
    rw [mul_one]
    exact h2.trans (le_mul_of_one_le_right h4 h3)
  · have := hχ.merge n n' π _ _ hπ (scl_merged hm t) (scl_mem_iff.2 hl) fun c c' hc => by
      rw [scl_diff ht0, div_le_iff₀ ht0]
      exact hd c c' hc
    rw [this]

/-- **Cutoffs for large velocities do not change states on smaller balls.** -/
theorem opt_cut (ι : Type) [Fintype ι] [DecidableEq ι] {χ : ∀ n, (Fin n → Pt) → ℝ} (hχ : FV P χ) {R : ℝ} (hR : 0 ≤ R) (h1 : ∀ n, ∀ l ∈ RS P n, (∀ c, ‖(l c).2.2‖ ≤ 2 * (R + 𝒞.r₀)) → χ n l = 1) (c : ℝ) (hc : 0 < c) :
    ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (v : T.Fam (Idx.single ι)) (Y' q : ℝ), Y' ≤ P.Y → IsState Em c t Y' q (fun _ => {x | dist x.2 0 ≤ R * t}) v → ‖opt 𝒞 t (dg ι χ) v - v‖ ≤ C * q / t := by
  obtain ⟨K, E, r, hr, hχ'⟩ := hχ
  have hfb : FB P K E P.ε₀ χ := { hχ' with merge := fun n n' π l l' hπ hm hl hd => hχ'.merge n n' π l l' hπ hm hl fun c c' hc => (hd c c' hc).trans hr.le }
  have hsb : SB P K E P.ε₀ P.ε₂ 1 (dg ι χ) := hfb.sb _
  obtain ⟨M, hM1, hM⟩ := SB.isSym (I := Idx.single ι) (J := Idx.single ι) P
  let K' : ℕ → ℝ := fun N => M * K N + (K N + 1)
  have hK1 : ∀ N, M * K N ≤ K' N := fun N => by dsimp only [K']; linarith [hsb.pos N]
  have hK2 : ∀ N, K N + 1 ≤ K' N := fun N => by
    have := mul_nonneg (by linarith : 0 ≤ M) (hsb.pos N)
    dsimp only [K']; linarith
  obtain ⟨C1, L1, g1⟩ := 𝒞.unit c hc 1
  obtain ⟨c2, hc2, C2, L2, g2⟩ := 𝒞.far K' c hc
  obtain ⟨L3, g3⟩ := 𝒞.add K'
  obtain ⟨C4, L4, g4⟩ := 𝒞.region K' c hc 1
  obtain ⟨t₀, ht₀, ht⟩ := ev_all (((good_times P 𝒞.r₀ 𝒞.r₀_pos.le (R + 1)).and (eventually_ge_atTop (max (max L1 L2) (max L3 L4)))).and (ev_exp_neg (-1) 1 hc2 (by norm_num : (0 : ℝ) < 1 / 20)))
  refine ⟨|C1| + |C2| + |C4|, t₀, by positivity, ht₀, fun t h2 v Y' q hY hv => ?_⟩
  obtain ⟨⟨⟨h3, -, h4, hcell, htame⟩, hL⟩, hexp⟩ := ht t h2
  simp only [max_le_iff] at hL
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hL
  have ht0 : 0 < t := by linarith
  have hq := hv.q_nonneg
  let B : Reg (Idx.single ι) := fun _ => {x | dist x.2 0 ≤ R * t}
  have hz : t ^ (1 + P.δ) = t * t ^ P.δ := by rw [Real.rpow_add ht0, Real.rpow_one]
  have hz0 : 0 < t ^ (1 + P.δ) := Real.rpow_pos_of_pos ht0 _
  have hRz : R * t ≤ t ^ (1 + P.δ) := by rw [hz]; nlinarith
  have hBw : ∀ w, B w ⊆ wide P t (Idx.single ι) w := fun w x hx => by
    have : dist x.2 0 ≤ R * t := hx
    change dist x.2 0 ≤ 4 * t ^ (1 + P.δ)
    linarith
  have hB : InBall P t B := fun w => (hBw w).trans (inBall_wide ht0.le _ w)
  -- the two symbols and their sum
  have s1 : IsSym P K' t 1 ((dg ι χ).scaled t) := isSym_monoK (hM K E _ _ 1 _ hsb le_rfl le_rfl t t h3 le_rfl).1 hK1
  let Ψ : Sym (Idx.single ι) (Idx.single ι) := Sym.diag fun _ n _ l => 1 + -((χ n (scl t l) : ℝ) : ℂ)
  have s2 : IsSym P K' t 1 Ψ := isSym_monoK ((one_sub_isFun hfb h3).isSym le_rfl ht0 (Idx.single ι)) hK2
  have hsum : (fun w z n o u l => (dg ι χ).scaled t w z n o u l + Ψ w z n o u l) = (Sym.diag fun _ _ _ _ => 1 : Sym (Idx.single ι) (Idx.single ι)) := by
    funext w z n o u l
    have hw : w = z := rfl
    simp only [Sym.scaled, dg, Sym.diag, Ψ, dif_pos hw]
    split_ifs
    · change ((χ n (scl t l) : ℝ) : ℂ) + (1 + -((χ n (scl t l) : ℝ) : ℂ)) = 1
      ring
    · ring
  have a1 := g3 t l3 B _ _ 1 1 s1 s2 (hcell _ _ hB) (htame _ _ _ _ hB) (htame _ _ _ _ hB)
  rw [hsum] at a1
  have a2 := g1 t l1 _ B v Y' q (hcell _ _ hB) hY hv
  have a3 := g2 t l2 _ _ Ψ 1 B v Y' q s2 (hcell _ _ hB) (htame _ _ _ _ hB) hY hv fun w z n o u l hl hin => by
    have hw : w = z := rfl
    simp only [Ψ, Sym.diag, dif_pos hw]
    have h5 : χ n (scl t l) = 1 := h1 n _ (scl_mem_iff.2 hl) fun c => by
      obtain ⟨y, hy, hxy⟩ := hin c
      have e1 : dist y 0 ≤ R * t := hy
      have e2 : dist (toPlane (l c).2.2) 0 ≤ (R + 𝒞.r₀) * t := by
        have := dist_triangle (toPlane (l c).2.2) y 0
        have e3 : dist (toPlane (l c).2.2) y ≤ 𝒞.r₀ * t := hxy
        linarith
      have e4 : ‖(l c).2.2‖ ≤ 2 * ((R + 𝒞.r₀) * t) := by
        rw [dist_zero_right, Prod.norm_def, max_le_iff] at e2
        have e5 : ‖(l c).2.2‖ ^ 2 = (l c).2.2 0 ^ 2 + (l c).2.2 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have e6 : ‖(l c).2.2 0‖ ≤ (R + 𝒞.r₀) * t := e2.1
        have e7 : ‖(l c).2.2 1‖ ≤ (R + 𝒞.r₀) * t := e2.2
        have e8 : 0 ≤ (R + 𝒞.r₀) * t := (norm_nonneg _).trans e6
        rw [Real.norm_eq_abs] at e6 e7
        have e9 : (l c).2.2 0 ^ 2 ≤ ((R + 𝒞.r₀) * t) ^ 2 := sq_le_sq' (abs_le.1 e6).1 (abs_le.1 e6).2
        have e10 : (l c).2.2 1 ^ 2 ≤ ((R + 𝒞.r₀) * t) ^ 2 := sq_le_sq' (abs_le.1 e7).1 (abs_le.1 e7).2
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by rw [e5]; nlinarith)
      change ‖t⁻¹ • (l c).2.2‖ ≤ _
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_le_iff₀ ht0]
      linarith
    rw [h5]
    simp
  have a4 := g4 t l4 _ _ ((dg ι χ).scaled t) 1 (wide P t _) B v Y' q s1 (hcell _ _ (inBall_wide ht0.le _)) (hcell _ _ hB) (htame _ _ _ _ (inBall_wide ht0.le _)) (htame _ _ _ _ hB) hY (hv.mono_reg hBw) hv
  have e1 : opt 𝒞 t (dg ι χ) v - v = (𝒞.op t (wide P t _) ((dg ι χ).scaled t) v - 𝒞.op t B ((dg ι χ).scaled t) v) + (𝒞.op t B (Sym.diag fun _ _ _ _ => 1) v - v) - 𝒞.op t B Ψ v := by
    rw [a1, _root_.add_apply]
    change 𝒞.op t (wide P t _) ((dg ι χ).scaled t) v - v = _
    abel
  rw [e1]
  have hp : t ^ (-((1 : ℕ) : ℝ)) = 1 / t := by rw [Nat.cast_one, Real.rpow_neg_one, one_div]
  rw [hp] at a2 a4
  rw [Real.rpow_neg_one, one_mul, ← one_div] at hexp
  have b2 : C1 * q * (1 / t) ≤ |C1| * q * (1 / t) := by gcongr; exact le_abs_self C1
  have b3 : C2 * 1 * q * Real.exp (-(c2 * t ^ (1 / 20 : ℝ))) ≤ |C2| * q * (1 / t) := by
    rw [mul_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C2) hq) hexp (Real.exp_pos _).le (by positivity)
  have b4 : C4 * 1 * q * (1 / t) ≤ |C4| * q * (1 / t) := by rw [mul_one]; gcongr; exact le_abs_self C4
  have n1 := norm_sub_le ((𝒞.op t (wide P t _) ((dg ι χ).scaled t) v - 𝒞.op t B ((dg ι χ).scaled t) v) + (𝒞.op t B (Sym.diag fun _ _ _ _ => 1) v - v)) (𝒞.op t B Ψ v)
  have n2 := norm_add_le (𝒞.op t (wide P t _) ((dg ι χ).scaled t) v - 𝒞.op t B ((dg ι χ).scaled t) v) (𝒞.op t B (Sym.diag fun _ _ _ _ => 1) v - v)
  have hsum' : (|C1| + |C2| + |C4|) * q / t = |C1| * q * (1 / t) + |C2| * q * (1 / t) + |C4| * q * (1 / t) := by ring
  rw [hsum']
  linarith

end

/-! ### Symbols with positions multiplied by `a` -/

section
variable {P : CalcParam} {I J : Idx} {F : Sym I J} {K : ℕ → ℝ}

/-- The symbol at the positions `a x`. -/
noncomputable def scS (a : ℝ) (F : Sym I J) : Sym I J := fun w z n o u l => F w z n o u (sclD a n l)

theorem sclD_mem {a : ℝ} {n : ℕ} {l : Fin n → Pt} : sclD a n l ∈ RS P n ↔ l ∈ RS P n := Iff.rfl

/-- A symbol of the class at the time one is a bounded symbol without room in the distances. -/
theorem sb_of_sym (h : IsSym P K 1 1 (F.scaled 1)) {E : ℝ} (hE : ∀ w z n o u l, F w z n o u l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ E) : SB P (fun N => |K N|) E P.ε₀ P.ε₂ 1 F := by
  classical
  have hF : F.scaled 1 = F := by
    funext w z n o u l
    simp only [Sym.scaled, inv_one, one_smul]
  rw [hF] at h
  refine ⟨zero_le_one, fun N => abs_nonneg _, h.perm, h.smooth, fun N w z n o u l hl => ?_, fun w z n o u l _ h0 => hE w z n o u l h0, fun w z n n' π o u l l' hπ hm hl hd => h.merge w z n n' π o u l l' hπ hm hl fun c c' hc => (hd c c' hc).trans (le_of_eq (mul_one _).symm),
    h.occupied, fun w z n o u l hl h0 c c' hc => by have := h.sep w z n o u l hl h0 c c' hc; rwa [mul_one] at this⟩
  have h1 := h.row N w n o l hl {z}
  rw [Finset.sum_singleton, Real.one_rpow, mul_one, mul_one] at h1
  have h2 : symDeriv 1 N (F w z n o u) l ≤ ∑ u, symDeriv 1 N (F w z n o u) l := Finset.single_le_sum (f := fun u => symDeriv 1 N (F w z n o u) l) (fun u _ => norm_nonneg _) (Finset.mem_univ u)
  have h3 : symDeriv 1 N (F w z n o u) l = ‖iteratedFDeriv ℝ N (F w z n o u) l‖ := by
    have e1 : (fun v => F w z n o u (movePts 1 l v)) = fun v => F w z n o u (l + v) := by
      funext v
      congr 1
      funext c
      simp only [movePts, one_smul]
      rfl
    rw [symDeriv, e1, iteratedFDeriv_comp_add_left, add_zero]
  rw [mul_one, ← h3]
  exact (h2.trans h1).trans (le_abs_self _)

theorem scS_sb {E r s a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (h : SB P K E r s 1 F) : SB P K (E / a) (r / a) (s / a) 1 (scS a F) := by
  have hd : ∀ {n : ℕ} (l : Fin n → Pt) c c', ‖(sclD a n l c).2.2 - (sclD a n l c').2.2‖ = a * ‖(l c).2.2 - (l c').2.2‖ := fun l c c' => by
    change ‖a • (l c).2.2 - a • (l c').2.2‖ = _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha.le]
  have hm : ∀ {n n' : ℕ} {π : Fin n → Fin n'} {l : Fin n → Pt} {l' : Fin n' → Pt}, MergedPts π l l' → MergedPts π (sclD a n l) (sclD a n' l') := fun {n n' π l l'} h j => by
    obtain ⟨h1, h2, h3⟩ := h j
    refine ⟨h1, h2, ?_⟩
    refine (smul_comm (l' j).1 a (l' j).2.2).trans ?_
    rw [h3, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => smul_comm a (l c).1 (l c).2.2
  refine ⟨h.amp, h.pos, fun w z n π o u l => h.perm w z n π o u (sclD a n l), fun w z n o u => (h.smooth w z n o u).comp (sclD a n).contDiff.contDiffOn fun l hl => hl, fun N w z n o u l hl => ?_, fun w z n o u l hl h0 c => ?_, fun w z n n' π o u l l' hπ hM hl hdd => ?_,
    fun w z n o u l h0 => h.occupied w z n o u _ h0, fun w z n o u l hl h0 c c' hc => ?_⟩
  · have h1 := norm_iteratedFDeriv_affine_le rs_open (h.smooth w z n o u) (sclD a n) (sclD_norm ha.le ha1 n) (sclD_mem (a := a).2 hl) N
    have e1 : (fun v => F w z n o u (sclD a n l + sclD a n v)) = fun v => scS a F w z n o u (l + v) := by
      funext v
      rw [← map_add]
      rfl
    rw [e1, iteratedFDeriv_comp_add_left, add_zero] at h1
    exact h1.trans (h.bound N w z n o u _ (sclD_mem.2 hl))
  · have h1 : ‖a • (l c).2.2‖ ≤ E := h.supp w z n o u _ (sclD_mem.2 hl) h0 c
    rw [norm_smul, Real.norm_of_nonneg ha.le] at h1
    rw [le_div_iff₀ ha]
    linarith
  · refine h.merge w z n n' π o u _ _ hπ (hm hM) (sclD_mem.2 hl) fun c c' hc => ?_
    rw [hd]
    have := hdd c c' hc
    rw [le_div_iff₀ ha] at this
    linarith
  · have h1 := h.sep w z n o u _ (sclD_mem.2 hl) h0 c c' hc
    rw [hd] at h1
    rw [div_le_iff₀ ha]
    linarith

/-- The scaled symbol is close to the symbol. -/
theorem scS_near {E r s a : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hE0 : 0 ≤ E) (h : SB P K E r s 1 F) (w z n o u) {l : Fin n → Pt} (hl : l ∈ RS P n) : ‖F w z n o u l - scS a F w z n o u l‖ ≤ K 1 * (2 * E) * (1 - a) := by
  have hK := h.pos 1
  by_cases h0 : F w z n o u l = 0 ∧ scS a F w z n o u l = 0
  · rw [h0.1, h0.2, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (by linarith)
  · have hx : ∀ c, ‖(l c).2.2‖ ≤ 2 * E := fun c => by
      by_cases h1 : F w z n o u l = 0
      · have h2 : scS a F w z n o u l ≠ 0 := fun h2 => h0 ⟨h1, h2⟩
        have h3 : ‖a • (l c).2.2‖ ≤ E := h.supp w z n o u _ (sclD_mem.2 hl) h2 c
        rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h3
        nlinarith [norm_nonneg (l c).2.2]
      · linarith [h.supp w z n o u l hl h1 c]
    -- the path from `a x` to `x`
    let γ : ℝ → (Fin n → Pt) := fun r => sclD (a + r * (1 - a)) n l
    let e : Fin n → Pt := fun c => (0, 0, (1 - a) • (l c).2.2)
    have hγ : ∀ r, HasDerivAt γ e r := fun r => by
      refine hasDerivAt_pi.2 fun c => ?_
      have h1 : HasDerivAt (fun r : ℝ => (a + r * (1 - a)) • (l c).2.2) ((1 - a) • (l c).2.2) r := by
        have := (((hasDerivAt_id r).mul_const (1 - a)).const_add a).smul_const (l c).2.2
        simpa using this
      exact (hasDerivAt_const r (l c).1).prodMk ((hasDerivAt_const r (l c).2.1).prodMk h1)
    have hγm : ∀ r, γ r ∈ RS P n := fun r => sclD_mem.2 hl
    have hen : ‖e‖ ≤ 2 * E * (1 - a) := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (by linarith))).2 fun c => ?_
      change ‖((0 : ℝ), (0 : Graf.V2), (1 - a) • (l c).2.2)‖ ≤ _
      rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - a)]
      have := mul_le_mul_of_nonneg_left (hx c) (by linarith : 0 ≤ 1 - a)
      have h2 : 0 ≤ 2 * E * (1 - a) := mul_nonneg (by linarith) (by linarith)
      exact max_le h2 (max_le h2 (by linarith))
    have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun r => F w z n o u (γ r)) (f' := fun r => fderiv ℝ (F w z n o u) (γ r) e) (C := K 1 * (2 * E) * (1 - a)) (fun r _ => ?_) (fun r _ => ?_)
    · have e1 : γ 1 = l := by
        funext c
        change ((l c).1, (l c).2.1, (a + 1 * (1 - a)) • (l c).2.2) = l c
        have : a + 1 * (1 - a) = 1 := by ring
        rw [this, one_smul]
      have e2 : γ 0 = sclD a n l := by simp only [γ, zero_mul, add_zero]
      rw [e1, e2] at key
      exact key
    · have h1 : DifferentiableAt ℝ (F w z n o u) (γ r) := ((h.smooth w z n o u).contDiffAt (rs_open.mem_nhds (hγm r))).differentiableAt (by simp)
      exact (h1.hasFDerivAt.comp_hasDerivAt r (hγ r)).hasDerivWithinAt
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 := h.bound 1 w z n o u _ (hγm r)
      rw [norm_iteratedFDeriv_one, mul_one] at h1
      calc _ ≤ K 1 * (2 * E * (1 - a)) := mul_le_mul h1 hen (norm_nonneg _) hK
        _ = _ := by ring

end

end IsingCompleteness.Vel
