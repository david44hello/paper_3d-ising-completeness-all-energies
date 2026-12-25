-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsSym

/-!
# Operations on bounded symbols of the velocities

The motion `advS h` and its derivative `derS`, products, functions of the configuration that do not see the factors, and block matrices.
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators
open Set Filter

/-! ### The motion -/

/-- The derivative of a function of configurations along the motion. -/
noncomputable def der {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (f : (Fin n → Pt) → E) (l : Fin n → Pt) : E := deriv (fun r : ℝ => f (adv r l)) 0

section
variable {P : CalcParam} {n n' : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Fin n → Pt) → E}

theorem der_congr {n₁ n₂ : ℕ} {f : (Fin n₁ → Pt) → E} {g : (Fin n₂ → Pt) → E} {l : Fin n₁ → Pt} {l' : Fin n₂ → Pt}
    (h : ∀ᶠ r : ℝ in nhds 0, f (adv r l) = g (adv r l')) : der f l = der g l' := Filter.EventuallyEq.deriv_eq h

/-- Everything about one function with bounded derivatives and bounded support. -/
theorem moved_facts (hf : CB f (RS P n)) {K : ℝ} (hK : ∀ l ∈ RS P n, f l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ K) :
    CB (der f) (RS P n) ∧ (∀ l ∈ RS P n, ∀ r ∈ JJ, DifferentiableAt ℝ (fun r : ℝ => f (adv r l)) r) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 → ∀ l ∈ RS P n, ‖f (adv h l) - f l - h • der f l‖ ≤ C * h ^ 2) ∧
    (∀ N : ℕ, ∃ C : ℝ, ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 → ∀ l ∈ RS P n, ‖iteratedFDeriv ℝ N (fun l => f (adv h l)) l‖ ≤ C) ∧
    (∀ N : ℕ, ∃ C : ℝ, ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 → ∀ l ∈ RS P n, ‖iteratedFDeriv ℝ N (fun l => f (adv h l) - f l) l‖ ≤ C * h) ∧
    ∀ h ∈ JJ, ContDiffOn ℝ (⊤ : ℕ∞) (fun l => f (adv h l)) (RS P n) := by
  have hW : IsOpen (JJ ×ˢ RS P n) := jj_open.prod rs_open
  have h1 := cb_moved hf hK
  have h2 : ∀ l ∈ RS P n, ∀ r ∈ JJ, HasDerivAt (fun r : ℝ => f (adv r l)) (pder (fun z : ℝ × (Fin n → Pt) => f (adv z.1 z.2)) (r, l)) r :=
    fun l hl r hr => h1.hasDerivAt hW ⟨hr, hl⟩
  have h3 : EqOn (der f) (fun l => pder (fun z : ℝ × (Fin n → Pt) => f (adv z.1 z.2)) (0, l)) (RS P n) := fun l hl => (h2 l hl 0 jj_zero).deriv
  refine ⟨((h1.pder hW).at jj_open rs_open jj_zero).congr rs_open h3, fun l hl r hr => (h2 l hl r hr).differentiableAt, ?_, fun N => ?_, fun N => ?_, fun h hh => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := h1.taylor jj_open rs_open
    refine ⟨C, hC0, fun h h0 hh l hl => ?_⟩
    have := hC h h0 (jj_Icc hh) l hl
    simp only [adv_zero] at this
    rw [h3 hl]
    exact this
  · obtain ⟨C, hC⟩ := h1.slice jj_open rs_open N
    exact ⟨C, fun h h0 hh l hl => hC h (jj_Icc hh ⟨h0, le_rfl⟩) l hl⟩
  · obtain ⟨C, -, hC⟩ := h1.lip jj_open rs_open N
    refine ⟨C, fun h h0 hh l hl => ?_⟩
    have := hC h h0 (jj_Icc hh) l hl
    simp only [adv_zero] at this
    exact this
  · exact h1.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun l hl => ⟨hh, hl⟩

/-- A statement about the positions that holds near `r = 0` along the motion. -/
theorem adv_near {l : Fin n → Pt} (hl : l ∈ RS P n) {c c' : Fin n} {a : ℝ} :
    (‖(l c).2.2 - (l c').2.2‖ < a → ∀ᶠ r : ℝ in nhds 0, ‖(adv r l c).2.2 - (adv r l c').2.2‖ < a) ∧ (a < ‖(l c).2.2‖ → ∀ᶠ r : ℝ in nhds 0, a < ‖(adv r l c).2.2‖) := by
  constructor
  · intro h
    have h1 : Continuous fun r : ℝ => ‖(adv r l c).2.2 - (adv r l c').2.2‖ := ((adv_continuous l c).sub (adv_continuous l c')).norm
    refine h1.continuousAt.eventually_lt continuousAt_const ?_
    simpa [adv_zero] using h
  · intro h
    refine continuousAt_const.eventually_lt (adv_continuous l c).norm.continuousAt ?_
    simpa [adv_zero] using h

theorem der_supp {K : ℝ} (hK : ∀ l ∈ RS P n, f l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ K) {l : Fin n → Pt} (hl : l ∈ RS P n) (h : der f l ≠ 0) (c : Fin n) : ‖(l c).2.2‖ ≤ K := by
  by_contra h1
  push Not at h1
  refine h ?_
  have h2 : (fun r : ℝ => f (adv r l)) =ᶠ[nhds 0] fun _ => 0 := by
    filter_upwards [(adv_near hl (c := c) (c' := c)).2 h1] with r hr
    by_contra h3
    exact absurd (hK _ (adv_mem_iff.2 hl) h3 c) (not_le.2 hr)
  simp only [der, h2.deriv_eq, deriv_const]

/-- The derivative at later points of the motion. -/
theorem der_adv {l : Fin n → Pt} {r : ℝ} (hr : DifferentiableAt ℝ (fun r : ℝ => f (adv r l)) r) : der f (adv r l) = (1 - r) • deriv (fun r : ℝ => f (adv r l)) r := by
  have h1 : (fun s : ℝ => f (adv s (adv r l))) = fun s : ℝ => (fun r : ℝ => f (adv r l)) (r + s - r * s) := by
    funext s
    rw [adv_adv]
  have h2 : HasDerivAt (fun s : ℝ => r + s - r * s) (1 - r) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add r).fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul r)
  rw [der, h1]
  have h3 : r + 0 - r * 0 = r := by ring
  have h4 : HasDerivAt (fun r : ℝ => f (adv r l)) (deriv (fun r : ℝ => f (adv r l)) r) (r + 0 - r * 0) := by
    rw [h3]
    exact hr.hasDerivAt
  exact (HasDerivAt.scomp (0 : ℝ) h4 h2).deriv

end

section
variable {P : CalcParam} {I J J' : Idx} {K K' : ℕ → ℝ} {S S' r r' s s' A A' : ℝ} {Λ Λ' : Sym I J}

/-- The symbol after the step `h`. -/
noncomputable def advS (h : ℝ) (Λ : Sym I J) : Sym I J := fun w z n o t l => Λ w z n o t (adv h l)

/-- The derivative of the symbol along the motion. -/
noncomputable def derS (Λ : Sym I J) : Sym I J := fun w z n o t => der (Λ w z n o t)

theorem VS.der [Finite I.W] [Finite J.W] (h : VS P Λ) : VS P (derS Λ) := by
  obtain ⟨K, S, r, s, h1, h2, h3, h4⟩ := h
  have hd : ∀ w z n o t, CB (derS Λ w z n o t) (RS P n) := fun w z n o t => (moved_facts (h4.cb w z n o t) (h4.supp w z n o t)).1
  have g1 : ∀ w z n (π : Equiv.Perm (Fin n)) o t l, derS Λ w z n (o ∘ π) (t ∘ π) (l ∘ π) = derS Λ w z n o t l := fun w z n π o t l => by
    refine der_congr (Eventually.of_forall fun r => ?_)
    rw [adv_perm]
    exact h4.perm w z n π o t _
  have g2 : ∀ w z n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) (t : Fin n' → J.ι z) l l', Function.Surjective π → MergedPts π l l' → l ∈ RS P n →
      (∀ c c', π c = π c' → ‖(l c).2.2 - (l c').2.2‖ ≤ (P.ε₀ + r) / 2) → derS Λ w z n (o ∘ π) (t ∘ π) l = derS Λ w z n' o t l' := fun w z n n' π o t l l' hπ hm hl hdd => by
    refine der_congr ?_
    have h5 : ∀ᶠ r' : ℝ in nhds 0, ∀ c c', π c = π c' → ‖(Vel.adv r' l c).2.2 - (Vel.adv r' l c').2.2‖ < r := by
      refine eventually_all.2 fun c => eventually_all.2 fun c' => ?_
      by_cases hc : π c = π c'
      · filter_upwards [(adv_near hl).1 ((hdd c c' hc).trans_lt (by linarith : (P.ε₀ + r) / 2 < r))] with r' hr' _ using hr'
      · exact Eventually.of_forall fun _ h => absurd h hc
    filter_upwards [h5] with r' hr'
    exact h4.merge w z n n' π o t _ _ hπ (merged_adv hπ (rs_sub_os hl) hm r') (adv_mem_iff.2 hl) fun c c' hc => (hr' c c' hc).le
  have g3 : ∀ w z n o t l, derS Λ w z n o t l ≠ 0 → Function.Surjective o ∧ Function.Surjective t := fun w z n o t l h0 => by
    by_contra h5
    refine h0 ?_
    have h6 : (fun r : ℝ => Λ w z n o t (Vel.adv r l)) = fun _ => 0 := by
      funext r
      by_contra h7
      exact h5 (h4.occupied w z n o t _ h7)
    simp only [derS, Vel.der, h6, deriv_const]
  have g4 : ∀ w z n o t, ∀ l ∈ RS P n, derS Λ w z n o t l ≠ 0 → ∀ c c', ¬(o c = o c' ↔ t c = t c') → s ≤ ‖(l c).2.2 - (l c').2.2‖ := fun w z n o t l hl h0 c c' hc => by
    by_contra h5
    push Not at h5
    refine h0 ?_
    have h6 : (fun r : ℝ => Λ w z n o t (Vel.adv r l)) =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [(adv_near hl).1 h5] with r' hr'
      by_contra h7
      exact absurd (h4.sep w z n o t _ (adv_mem_iff.2 hl) h7 c c' hc) (not_le.2 hr')
    simp only [derS, Vel.der, h6.deriv_eq, deriv_const]
  obtain ⟨K', hK'⟩ := sb_of (P := P) (Λ := derS Λ) g1 hd (fun w z n o t l hl h0 c => der_supp (h4.supp w z n o t) hl h0 c) g2 g3 g4
  exact ⟨K', S, _, s, by linarith, by linarith, h3, hK'⟩

/-- After a small step the symbol is a symbol with the same constants, and the change is of the order of the step. -/
theorem VS.adv [Finite I.W] [Finite J.W] (h : VS P Λ) : ∃ (K : ℕ → ℝ) (S h₀ : ℝ), 0 < h₀ ∧ h₀ ≤ 1 / 2 ∧ ∀ h : ℝ, 0 ≤ h → h ≤ h₀ →
    SB P K S P.ε₀ P.ε₂ 1 (advS h Λ) ∧ SB P K S P.ε₀ P.ε₂ h (fun w z n o t l => advS h Λ w z n o t l - Λ w z n o t l) := by
  obtain ⟨K, S, r, s, h1, h2, h3, h4⟩ := h
  have hc1 : ∀ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ w z n o t, ∀ l ∈ RS P n, ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 → ‖iteratedFDeriv ℝ N (fun l => Λ w z n o t (Vel.adv h l)) l‖ ≤ C := fun N =>
    unif (P := P) (fun w z n o t l C => ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 → ‖iteratedFDeriv ℝ N (fun l => Λ w z n o t (Vel.adv h l)) l‖ ≤ C)
      (fun _ _ _ _ _ _ _ _ hC h' h h0 hh => (h' h h0 hh).trans hC)
      fun w z n o t => ((moved_facts (h4.cb w z n o t) (h4.supp w z n o t)).2.2.2.1 N).imp fun C hC l hl h h0 hh => hC h h0 hh l hl
  have hc2 : ∀ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ w z n o t, ∀ l ∈ RS P n, ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 →
      ‖iteratedFDeriv ℝ N (fun l => Λ w z n o t (Vel.adv h l) - Λ w z n o t l) l‖ ≤ C * h := fun N =>
    unif (P := P) (fun w z n o t l C => ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 → ‖iteratedFDeriv ℝ N (fun l => Λ w z n o t (Vel.adv h l) - Λ w z n o t l) l‖ ≤ C * h)
      (fun _ _ _ _ _ _ _ _ hC h' h h0 hh => (h' h h0 hh).trans (mul_le_mul_of_nonneg_right hC h0))
      fun w z n o t => ((moved_facts (h4.cb w z n o t) (h4.supp w z n o t)).2.2.2.2.1 N).imp fun C hC l hl h h0 hh => hC h h0 hh l hl
  choose C1 hC10 hC1 using hc1
  choose C2 hC20 hC2 using hc2
  let h₀ := min (1 / 2) (min ((r - P.ε₀) / 3) ((s - P.ε₂) / 3))
  have hh₀ : 0 < h₀ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have e1 : h₀ ≤ 1 / 2 := min_le_left _ _
  have e2 : h₀ ≤ (r - P.ε₀) / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : h₀ ≤ (s - P.ε₂) / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hS' : ∀ h : ℝ, 0 ≤ h → h ≤ h₀ → ∀ w z n o t, ∀ l ∈ RS P n, Λ w z n o t (Vel.adv h l) ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ 2 * (|S| + 2) := fun h h0 hh w z n o t l hl hne c => by
    have h5 := h4.supp w z n o t _ (adv_mem_iff.2 hl) hne c
    have h6 := adv_norm_ge hl c (h := h) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h7 : 1 / 2 * ‖(l c).2.2‖ ≤ (1 - h) * ‖(l c).2.2‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith [le_abs_self S]
  have hmg : ∀ h : ℝ, 0 ≤ h → h ≤ h₀ → ∀ w z n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) (t : Fin n' → J.ι z) l l', Function.Surjective π → MergedPts π l l' → l ∈ RS P n →
      (∀ c c', π c = π c' → ‖(l c).2.2 - (l c').2.2‖ ≤ P.ε₀) → Λ w z n (o ∘ π) (t ∘ π) (Vel.adv h l) = Λ w z n' o t (Vel.adv h l') := fun h h0 hh w z n n' π o t l l' hπ hm hl hd =>
    h4.merge w z n n' π o t _ _ hπ (merged_adv hπ (rs_sub_os hl) hm h) (adv_mem_iff.2 hl) fun c c' hc => by
      have := (adv_diff hl c c' h0 (by linarith)).1
      linarith [hd c c' hc]
  have hsp : ∀ h : ℝ, 0 ≤ h → h ≤ h₀ → ∀ w z n o t, ∀ l ∈ RS P n, Λ w z n o t (Vel.adv h l) ≠ 0 → ∀ c c', ¬(o c = o c' ↔ t c = t c') → P.ε₂ ≤ ‖(l c).2.2 - (l c').2.2‖ :=
    fun h h0 hh w z n o t l hl hne c c' hc => by
      have h5 := h4.sep w z n o t _ (adv_mem_iff.2 hl) hne c c' hc
      have := (adv_diff hl c c' h0 (by linarith)).1
      linarith
  refine ⟨fun N => max (C1 N) (C2 N), 2 * (|S| + 2), h₀, hh₀, e1, fun h h0 hh => ⟨?_, ?_⟩⟩
  · refine { amp := zero_le_one, pos := fun N => (hC10 N).trans (le_max_left _ _), perm := ?_, smooth := ?_, bound := ?_, supp := hS' h h0 hh, merge := hmg h h0 hh, occupied := ?_, sep := hsp h h0 hh }
    · exact fun w z n π o t l => h4.perm w z n π o t (Vel.adv h l)
    · exact fun w z n o t => (moved_facts (h4.cb w z n o t) (h4.supp w z n o t)).2.2.2.2.2 h (jj_Icc (hh.trans e1) ⟨h0, le_rfl⟩)
    · intro N w z n o t l hl
      rw [mul_one]
      exact (hC1 N w z n o t l hl h h0 (hh.trans e1)).trans (le_max_left _ _)
    · exact fun w z n o t l hne => h4.occupied w z n o t _ hne
  · have hz := h4.mono (fun N => le_rfl) (show S ≤ 2 * (|S| + 2) by linarith [le_abs_self S, abs_nonneg S]) h1.le h3.le le_rfl
    refine { amp := h0, pos := fun N => (hC10 N).trans (le_max_left _ _), perm := ?_, smooth := ?_, bound := ?_, supp := ?_, merge := ?_, occupied := ?_, sep := ?_ }
    · intro w z n π o t l
      exact congrArg₂ (· - ·) (h4.perm w z n π o t (Vel.adv h l)) (h4.perm w z n π o t l)
    · exact fun w z n o t => ((moved_facts (h4.cb w z n o t) (h4.supp w z n o t)).2.2.2.2.2 h (jj_Icc (hh.trans e1) ⟨h0, le_rfl⟩)).sub (h4.smooth w z n o t)
    · intro N w z n o t l hl
      exact (hC2 N w z n o t l hl h h0 (hh.trans e1)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
    · intro w z n o t l hl hne c
      by_cases h6 : Λ w z n o t l = 0
      · exact hS' h h0 hh w z n o t l hl (fun h7 => hne (by simp only [advS, h6, h7, sub_zero])) c
      · exact hz.supp w z n o t l hl h6 c
    · intro w z n n' π o t l l' hπ hm hl hd
      exact congrArg₂ (· - ·) (hmg h h0 hh w z n n' π o t l l' hπ hm hl hd) (hz.merge w z n n' π o t l l' hπ hm hl hd)
    · intro w z n o t l hne
      by_cases h6 : Λ w z n o t l = 0
      · exact h4.occupied w z n o t (Vel.adv h l) (fun h7 => hne (by simp only [advS, h6, h7, sub_zero]))
      · exact h4.occupied w z n o t l h6
    · intro w z n o t l hl hne
      by_cases h6 : Λ w z n o t l = 0
      · exact hsp h h0 hh w z n o t l hl (fun h7 => hne (by simp only [advS, h6, h7, sub_zero]))
      · exact hz.sep w z n o t l hl h6

/-- The first Taylor polynomial along the motion, uniformly. -/
theorem VS.taylor [Finite I.W] [Finite J.W] (h : VS P Λ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w z n o t, ∀ l ∈ RS P n, ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 →
    ‖advS h Λ w z n o t l - Λ w z n o t l - h • derS Λ w z n o t l‖ ≤ C * h ^ 2 := by
  obtain ⟨K, S, r, s, h1, h2, h3, h4⟩ := h
  refine unif (P := P) (fun w z n o t l C => ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 → ‖advS h Λ w z n o t l - Λ w z n o t l - h • derS Λ w z n o t l‖ ≤ C * h ^ 2)
    (fun _ _ _ _ _ _ _ _ hC h' h h0 hh => (h' h h0 hh).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg h))) fun w z n o t => ?_
  obtain ⟨C, -, hC⟩ := (moved_facts (h4.cb w z n o t) (h4.supp w z n o t)).2.2.1
  exact ⟨C, fun l hl h h0 hh => hC h h0 hh l hl⟩

theorem VS.differentiableAt (h : VS P Λ) (w z n o t) {l : Fin n → Pt} (hl : l ∈ RS P n) {r : ℝ} (hr : r ∈ JJ) : DifferentiableAt ℝ (fun r : ℝ => Λ w z n o t (Vel.adv r l)) r := by
  obtain ⟨K, S, r', s, h1, h2, h3, h4⟩ := h
  exact (moved_facts (h4.cb w z n o t) (h4.supp w z n o t)).2.1 l hl r hr

/-! ### Products -/

/-- The product of two symbols. -/
theorem SB.comp [Fintype J.W] {Λ' : Sym J J'} (P : CalcParam) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (K K' : ℕ → ℝ) (S r s A A' : ℝ) (Λ : Sym I J) (Λ' : Sym J J'), r < s → SB P K S r s A Λ → SB P K' S r s A' Λ' →
    SB P (fun N => M * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * K' i * K (N - i)) S r s (A * A') (Λ'.comp Λ) := by
  classical
  refine ⟨∑ y : J.W, ((Fintype.card (J.ι y) : ℝ) + 1) ^ nmax P, Finset.sum_nonneg fun _ _ => by positivity, fun K K' S r s A A' Λ Λ' hrs h h' => ?_⟩
  have e : ∀ w z n o t l, Λ'.comp Λ w z n o t l = ∑ y : J.W, ∑ a : Fin n → J.ι y, Λ' y z n a t l * Λ w y n o a l := fun w z n o t l => tsum_fintype _
  have hne : ∀ w z n o t l, Λ'.comp Λ w z n o t l ≠ 0 → ∃ (y : J.W) (a : Fin n → J.ι y), Λ' y z n a t l ≠ 0 ∧ Λ w y n o a l ≠ 0 := fun w z n o t l h0 => by
    rw [e] at h0
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact ⟨y, a, left_ne_zero_of_mul ha, right_ne_zero_of_mul ha⟩
  have hK0 : ∀ N, 0 ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * K' i * K (N - i) := fun N =>
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h'.pos i)) (h.pos _)
  refine { amp := mul_nonneg h.amp h'.amp, pos := fun N => mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (hK0 N), perm := ?_, smooth := ?_, bound := ?_, supp := ?_, merge := ?_, occupied := ?_, sep := ?_ }
  · intro w z n π o t l
    rw [e, e]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine (Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl _)) _ _ fun a => ?_).symm
    have h1 : (Equiv.arrowCongr π.symm (Equiv.refl (J.ι y))) a = a ∘ π := rfl
    rw [h1, h.perm, h'.perm]
  · intro w z n o t
    refine ContDiffOn.congr (f := fun l => ∑ y : J.W, ∑ a : Fin n → J.ι y, Λ' y z n a t l * Λ w y n o a l) ?_ fun l _ => e w z n o t l
    exact ContDiffOn.sum fun y _ => ContDiffOn.sum fun a _ => (h'.smooth y z n a t).mul (h.smooth w y n o a)
  · intro N w z n o t l hl
    have h1 : Λ'.comp Λ w z n o t = fun l => ∑ y : J.W, ∑ a : Fin n → J.ι y, Λ' y z n a t l * Λ w y n o a l := funext fun l => e w z n o t l
    have hat : ∀ y a, ContDiffAt ℝ N (fun l => Λ' y z n a t l * Λ w y n o a l) l := fun y a =>
      (((h'.smooth y z n a t).mul (h.smooth w y n o a)).contDiffAt (rs_open.mem_nhds hl)).of_le (by exact_mod_cast le_top)
    have hB : ∀ y a, ‖iteratedFDeriv ℝ N (fun l => Λ' y z n a t l * Λ w y n o a l) l‖ ≤ (∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * K' i * K (N - i)) * (A * A') := fun y a => by
      have h2 := norm_iteratedFDerivWithin_mul_le (n := N) (h'.smooth y z n a t) (h.smooth w y n o a) (rs_open (P := P) (n := n)).uniqueDiffOn hl (by exact_mod_cast le_top)
      rw [iteratedFDerivWithin_of_isOpen N rs_open hl] at h2
      refine h2.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [iteratedFDerivWithin_of_isOpen i rs_open hl, iteratedFDerivWithin_of_isOpen (N - i) rs_open hl]
      have h3 := h'.bound i y z n a t l hl
      have h4 := h.bound (N - i) w y n o a l hl
      have h5 : 0 ≤ K' i * A' := mul_nonneg (h'.pos i) h'.amp
      calc (N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (Λ' y z n a t) l‖ * ‖iteratedFDeriv ℝ (N - i) (Λ w y n o a) l‖ ≤ (N.choose i : ℝ) * (K' i * A') * (K (N - i) * A) := by gcongr
        _ = _ := by ring
    rw [h1, iteratedFDeriv_fun_sum_apply fun y _ => ContDiffAt.sum fun a _ => hat y a]
    refine (norm_sum_le _ _).trans ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [iteratedFDeriv_fun_sum_apply fun a _ => hat y a]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ _ fun a _ => hB y a).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hK0 N) (mul_nonneg h.amp h'.amp))
    push_cast
    calc (Fintype.card (J.ι y) : ℝ) ^ n ≤ ((Fintype.card (J.ι y) : ℝ) + 1) ^ n := by gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (J.ι y))]) (rs_card' hl)
  · intro w z n o t l hl h0 c
    obtain ⟨y, a, h1, h2⟩ := hne w z n o t l h0
    exact h.supp w y n o a l hl h2 c
  · intro w z n n' π o t l l' hπ hm hl hd
    rw [e, e]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine (Fintype.sum_of_injective (fun a : Fin n' → J.ι y => a ∘ π) hπ.injective_comp_right _ _ (fun a ha => ?_) fun a => ?_).symm
    · by_contra h1
      have h2 := right_ne_zero_of_mul h1
      refine ha ⟨fun j => a (Function.surjInv hπ j), funext fun c => ?_⟩
      by_contra h3
      have h4 : π (Function.surjInv hπ (π c)) = π c := Function.surjInv_eq hπ (π c)
      have h5 := h.sep w y n _ _ l hl h2 (Function.surjInv hπ (π c)) c fun h6 => h3 (h6.1 (by simp only [Function.comp_apply, h4]))
      linarith [hd _ _ h4]
    · rw [h.merge w y n n' π o a l l' hπ hm hl hd, h'.merge y z n n' π a t l l' hπ hm hl hd]
  · intro w z n o t l h0
    obtain ⟨y, a, h1, h2⟩ := hne w z n o t l h0
    exact ⟨(h.occupied w y n o a l h2).1, (h'.occupied y z n a t l h1).2⟩
  · intro w z n o t l hl h0 c c' hc
    obtain ⟨y, a, h1, h2⟩ := hne w z n o t l h0
    by_cases h3 : o c = o c' ↔ a c = a c'
    · exact h'.sep y z n a t l hl h1 c c' fun h4 => hc (h3.trans h4)
    · exact h.sep w y n o a l hl h2 c c' h3

theorem VS.comp [Fintype J.W] {Λ' : Sym J J'} (h : VS P Λ) (h' : VS P Λ') : VS P (Λ'.comp Λ) := by
  obtain ⟨K, S, r, s, h1, h2, h3, h4, h5⟩ := h.common h'
  obtain ⟨M, -, hM⟩ := SB.comp (I := I) (J := J) (J' := J') (Λ' := Λ') P
  have := hM K K S r s 1 1 Λ Λ' h2 h4 h5
  rw [mul_one] at this
  exact ⟨_, S, r, s, h1, h2, h3, this⟩

end

/-! ### Functions of the configuration -/

/-- Real functions of the configuration that do not see the factors, with bounded derivatives, bounded support, and a merging distance `r`. -/
structure FB (P : CalcParam) (K : ℕ → ℝ) (S r : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ) : Prop where
  pos : ∀ N, 0 ≤ K N
  perm : ∀ n (π : Equiv.Perm (Fin n)) l, f n (l ∘ π) = f n l
  smooth : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (RS P n)
  bound : ∀ N n, ∀ l ∈ RS P n, ‖iteratedFDeriv ℝ N (f n) l‖ ≤ K N
  supp : ∀ n, ∀ l ∈ RS P n, f n l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ S
  merge : ∀ n n' (π : Fin n → Fin n') l l', Function.Surjective π → MergedPts π l l' → l ∈ RS P n → (∀ c c', π c = π c' → ‖(l c).2.2 - (l c').2.2‖ ≤ r) → f n l = f n' l'

/-- Functions of the configuration with some room in the merging distance. -/
def FV (P : CalcParam) (f : ∀ n, (Fin n → Pt) → ℝ) : Prop := ∃ (K : ℕ → ℝ) (S r : ℝ), P.ε₀ < r ∧ FB P K S r f

/-- The symbol of a function of the configuration, for a family with one component. -/
noncomputable def dg (ι : Type) [Fintype ι] [DecidableEq ι] (f : ∀ n, (Fin n → Pt) → ℝ) : Sym (Idx.single ι) (Idx.single ι) := Sym.diag fun _ n _ l => (f n l : ℂ)

section
variable {P : CalcParam} {ι : Type} [Fintype ι] [DecidableEq ι] {f g : ∀ n, (Fin n → Pt) → ℝ}

theorem dg_apply (w z : (Idx.single ι).W) (n : ℕ) (o : Fin n → (Idx.single ι).ι w) (t : Fin n → (Idx.single ι).ι z) (l : Fin n → Pt)
    [Decidable (@Eq (Fin n → ι) o t ∧ @Function.Surjective (Fin n) ι o)] :
    dg ι f w z n o t l = if @Eq (Fin n → ι) o t ∧ @Function.Surjective (Fin n) ι o then (f n l : ℂ) else 0 := by
  have h : w = z := rfl
  unfold dg Sym.diag
  refine (dif_pos h).trans ?_
  by_cases h1 : @Eq (Fin n → ι) o t ∧ @Function.Surjective (Fin n) ι o
  · rw [if_pos h1]
    exact if_pos h1
  · rw [if_neg h1]
    exact if_neg h1

theorem FB.sb {K : ℕ → ℝ} {S r : ℝ} (h : FB P K S r f) (s : ℝ) : SB P K S r s 1 (dg ι f) := by
  classical
  have hne : ∀ w z n (o t : Fin n → ι) l, dg ι f w z n o t l ≠ 0 → (o = t ∧ Function.Surjective o) ∧ f n l ≠ 0 := fun w z n o t l h0 => by
    rw [dg_apply w z n o t l] at h0
    by_cases h1 : o = t ∧ Function.Surjective o
    · rw [if_pos h1] at h0
      exact ⟨h1, by exact_mod_cast h0⟩
    · exact absurd (if_neg h1) h0
  have hfun : ∀ w z n (o t : Fin n → ι), (o = t ∧ Function.Surjective o) → dg ι f w z n o t = fun l => (f n l : ℂ) := fun w z n o t h1 => funext fun l => by rw [dg_apply w z n o t l]; exact if_pos h1
  have hfun' : ∀ w z n (o t : Fin n → ι), ¬(o = t ∧ Function.Surjective o) → dg ι f w z n o t = fun l => 0 := fun w z n o t h1 => funext fun l => by rw [dg_apply w z n o t l]; exact if_neg h1
  refine { amp := zero_le_one, pos := h.pos, perm := ?_, smooth := ?_, bound := ?_, supp := ?_, merge := ?_, occupied := ?_, sep := ?_ }
  · intro w z n π (o : Fin n → ι) (t : Fin n → ι) l
    have h1 : (o ∘ π = t ∘ π ∧ Function.Surjective (o ∘ π)) ↔ (o = t ∧ Function.Surjective o) :=
      and_congr π.surjective.injective_comp_right.eq_iff (π.surjective_comp o)
    by_cases h2 : o = t ∧ Function.Surjective o
    · exact (congrFun (hfun w z n _ _ (h1.2 h2)) _).trans ((congrArg _ (h.perm n π l)).trans (congrFun (hfun w z n _ _ h2) l).symm)
    · exact (congrFun (hfun' w z n _ _ (mt h1.1 h2)) _).trans (congrFun (hfun' w z n _ _ h2) l).symm
  · intro w z n o t
    by_cases h1 : o = t ∧ Function.Surjective o
    · rw [hfun w z n o t h1]
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn (h.smooth n)
    · rw [hfun' w z n o t h1]
      exact contDiffOn_const
  · intro N w z n o t l hl
    rw [mul_one]
    by_cases h1 : o = t ∧ Function.Surjective o
    · rw [hfun w z n o t h1]
      have h2 := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (((h.smooth n).contDiffAt (rs_open.mem_nhds hl)).of_le (m := N) (by exact_mod_cast le_top)) le_rfl
      exact h2.trans_le (h.bound N n l hl)
    · rw [hfun' w z n o t h1]
      have h3 : iteratedFDeriv ℝ N (fun _ : Fin n → Pt => (0 : ℂ)) l = 0 := by
        rw [iteratedFDeriv_fun_zero]
        rfl
      rw [h3, norm_zero]
      exact h.pos N
  · intro w z n o t l hl h0
    exact h.supp n l hl (hne w z n o t l h0).2
  · intro w z n n' π (o : Fin n' → ι) (t : Fin n' → ι) l l' hπ hm hl hd
    have h1 : (o ∘ π = t ∘ π ∧ Function.Surjective (o ∘ π)) ↔ (o = t ∧ Function.Surjective o) :=
      and_congr hπ.injective_comp_right.eq_iff ⟨fun h => h.of_comp, fun h => h.comp hπ⟩
    by_cases h2 : o = t ∧ Function.Surjective o
    · exact (congrFun (hfun w z n _ _ (h1.2 h2)) _).trans ((congrArg _ (h.merge n n' π l l' hπ hm hl hd)).trans (congrFun (hfun w z n' _ _ h2) l').symm)
    · exact (congrFun (hfun' w z n _ _ (mt h1.1 h2)) _).trans (congrFun (hfun' w z n' _ _ h2) l').symm
  · intro w z n o t l h0
    obtain ⟨⟨h1, h2⟩, -⟩ := hne w z n o t l h0
    exact ⟨h2, h1 ▸ h2⟩
  · intro w z n o t l hl h0 c c' hc
    obtain ⟨⟨h1, h2⟩, -⟩ := hne w z n o t l h0
    subst h1
    exact absurd Iff.rfl hc

theorem FV.vs (h : FV P f) : VS P (dg ι f) := by
  obtain ⟨K, S, r, h1, h2⟩ := h
  exact ⟨K, S, r, max (r + 1) (P.ε₂ + 1), h1, (lt_add_one r).trans_le (le_max_left _ _), (lt_add_one _).trans_le (le_max_right _ _), h2.sb _⟩

end

end IsingCompleteness.Vel
