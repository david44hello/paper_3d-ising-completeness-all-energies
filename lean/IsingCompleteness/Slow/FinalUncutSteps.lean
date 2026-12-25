-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalUncutSteps3

/-!
# Assembly of `uncut_localized` from Steps (1), (2), and (3)

Combines `uncut_step_nil`, `uncut_step_singleton`, and `uncut_step_cons2` by induction on `ρs : List ℝ`,
handles empty-factor components via `Steps.empty_local` / `Steps.empty_occ` / `Steps.empty_energies`,
derives `LocFam` via `atom_locFam`, and proves the `atTop` inner-product bound via Bessel (`exists_atoms_le`).
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter
open IsingCompleteness.Fin6.Tight

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-! ### List-error bound and list induction on nonempty-factor families -/

theorem errS_drop_one_le {C₃ M : ℝ} (a : ℝ) (_hM1 : 1 ≤ M) {ρs : List ℝ} {X₀ : ℝ} (hadm : Adm C₃ M ρs X₀) :
    errS a (ρs.drop 1) ≤ errS a ρs := by
  rcases ρs with _ | ⟨ρ, rest⟩
  · simp [errS]
  · dsimp only [List.drop]
    simp only [errS, List.map_cons, List.sum_cons]
    have hρ0 : 0 ≤ ρ := (sq_nonneg M).trans hadm.1
    exact le_add_of_nonneg_left (Real.rpow_nonneg hρ0 _)

set_option maxHeartbeats 400000 in
/-- Full induction over `ρs : List ℝ` on states vanishing on empty-factor components. -/
theorem uncut_list_induction (𝒞 : Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃)
    {b₁ Λ₁ : ℝ} {φ₁ : ℝ → ℝ} (hφ₁ : Cutoff T (9 / 16 * P.Y) b₁ Λ₁ φ₁) (hb₁ : b₁ ≤ 5 / 8 * P.Y) :
    ∃ (C_ind D_err D_tot M_ind : ℝ), 0 ≤ C_ind ∧ 0 ≤ D_err ∧ D_err ≤ D_tot ∧ 3 ≤ M_ind ∧
      ∀ M ≥ M_ind, ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X₀ : ℝ),
        InBalls X₀ B → Adm C₃ M ρs X₀ →
        ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (logS ρs) * Y' ≤ P.Y / 2 →
          (∀ w, IsEmpty (I.ι w) → v w = 0) →
          IsState Em 1 (topS M ρs) Y' q B v →
            ∃ (σ : ℝ) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) (F : T.Fam I),
              M ≤ σ ∧
              (∀ ρ rest, ρs = ρ :: rest → σ ≤ ρ) ∧
              σ ≤ Real.exp (M ^ (1 / 100 : ℝ)) ∧
              (∀ w, (N w).Nonempty → Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P) ∧
              (∀ ρ rest, ρs = ρ :: rest → ∀ w, ∀ z ∈ N w, cellB C₃ σ z ⊆ nbhd ((2 * C₃ + 1) * ρ) (B w)) ∧
              (∀ w z, z ∉ N w → G ⟨w, z⟩ = 0) ∧
              ‖G‖ ≤ Real.exp (D_err * errS (P.δ / 4) ρs) * q ∧
              IsSum N (atomF Em hφ₁ C₃ σ I G) F ∧
              ‖uncutVec 𝒞 Z C₃ ρs I B v - F‖ ≤
                C_ind * (errS (P.δ / 20) ρs + errS (P.δ / 4) (ρs.drop 1) + Real.exp (-(M ^ (1 / 20 : ℝ)))) *
                  Real.exp (D_tot * errS (P.δ / 4) ρs) * q := by
  have hC₃4 : 4 ≤ C₃ := by linarith only [hZ.C_ge, hC₃]
  have hC₃1 : 1 ≤ C₃ := by linarith only [hC₃4]
  obtain ⟨M_nil, hM_nil3, h_nil⟩ := uncut_step_nil 𝒞 hIn hω hm Z hC₃4 hφ₁
  obtain ⟨C_sng, D_sng, M_sng, hCsng0, hDsng0, _, h_sng⟩ := uncut_step_singleton 𝒞 hIn hω hm hZ hC₃ hφ₁ hb₁
  obtain ⟨C_st3, D_err, D_tot, M_st3, hCst30, hDsng_le, hDerr_le, _, h_st3⟩ :=
    uncut_step_cons2 𝒞 hIn hω hm hZ hC₃ hφ₁ hb₁ D_sng hDsng0
  let C_ind : ℝ := max 4 (max C_sng C_st3)
  let M_ind : ℝ := max M_nil (max M_sng M_st3)
  have hDerr0 : 0 ≤ D_err := hDsng0.trans hDsng_le
  have hDtot0 : 0 ≤ D_tot := hDerr0.trans hDerr_le
  refine ⟨C_ind, D_err, D_tot, M_ind, by positivity, hDerr0, hDerr_le,
    hM_nil3.trans (le_max_left _ _), fun M hM => ?_⟩
  have hM_nil : M_nil ≤ M := (le_max_left _ _).trans hM
  have hM_sng : M_sng ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM_st3 : M_st3 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM1 : 1 ≤ M := by linarith only [hM_nil3.trans hM_nil]
  suffices hlen : ∀ (n : ℕ) (ρs : List ℝ), ρs.length = n →
      ∀ (I : Idx) (B : Reg I) (X₀ : ℝ), InBalls X₀ B → Adm C₃ M ρs X₀ →
      ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (logS ρs) * Y' ≤ P.Y / 2 →
        (∀ w, IsEmpty (I.ι w) → v w = 0) → IsState Em 1 (topS M ρs) Y' q B v →
          ∃ (σ : ℝ) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) (F : T.Fam I),
            M ≤ σ ∧
            (∀ ρ rest, ρs = ρ :: rest → σ ≤ ρ) ∧
            σ ≤ Real.exp (M ^ (1 / 100 : ℝ)) ∧
            (∀ w, (N w).Nonempty → Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P) ∧
            (∀ ρ rest, ρs = ρ :: rest → ∀ w, ∀ z ∈ N w, cellB C₃ σ z ⊆ nbhd ((2 * C₃ + 1) * ρ) (B w)) ∧
            (∀ w z, z ∉ N w → G ⟨w, z⟩ = 0) ∧
            ‖G‖ ≤ Real.exp (D_err * errS (P.δ / 4) ρs) * q ∧
            IsSum N (atomF Em hφ₁ C₃ σ I G) F ∧
            ‖uncutVec 𝒞 Z C₃ ρs I B v - F‖ ≤
              C_ind * (errS (P.δ / 20) ρs + errS (P.δ / 4) (ρs.drop 1) + Real.exp (-(M ^ (1 / 20 : ℝ)))) *
                Real.exp (D_tot * errS (P.δ / 4) ρs) * q from
    fun ρs => hlen ρs.length ρs rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ρs hn I B X₀ hB hadm v Y' q hY'0 hY' hv_emp hv
    have hq0 : 0 ≤ q := (norm_nonneg v).trans hv.norm
    rcases ρs with _ | ⟨ρ, _ | ⟨σ₁, rest'⟩⟩
    · -- Case 1: `[]`
      have hY'_nil : Y' ≤ P.Y / 2 := by simpa [logS] using hY'
      obtain ⟨σ, N, G, F, hMσ, hσ_exp, hNk, hG0, hGq, hF, herr⟩ :=
        h_nil M hM_nil I B X₀ hB hadm v Y' q hY'0 hY'_nil hv_emp hv
      refine ⟨σ, N, G, F, hMσ, by simp, hσ_exp, hNk, by simp, hG0, ?_, hF, ?_⟩
      · simpa [errS] using hGq
      · dsimp only [List.drop]
        simp only [errS, List.map_nil, List.sum_nil, zero_add, mul_zero, Real.exp_zero, mul_one]
        exact herr.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left 4 _) (Real.exp_pos _).le) hq0)
    · -- Case 2: `[ρ]`
      obtain ⟨N, G, F, hNk, hnbhd, hG0, hGq, hF, herr⟩ :=
        h_sng M hM_sng ρ I B X₀ hB hadm v Y' q hY'0 hY' hv_emp hv
      have hMρ : M ≤ ρ := (le_self_pow₀ hM1 (by norm_num)).trans hadm.1
      have hρ0 : 0 < ρ := by linarith only [hM1, hMρ]
      have hρ_exp : ρ ≤ Real.exp (M ^ (1 / 100 : ℝ)) :=
        (le_mul_of_one_le_left hρ0.le hC₃1).trans hadm.2.2.2
      refine ⟨ρ, N, G, F, hMρ, ?_, hρ_exp, hNk, ?_, hG0, ?_, hF, ?_⟩
      · intro ρ' _ heq; obtain ⟨rfl, _⟩ := List.cons.inj heq; exact le_rfl
      · intro ρ' _ heq; obtain ⟨rfl, _⟩ := List.cons.inj heq; exact hnbhd
      · refine hGq.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hq0)
        exact mul_le_mul_of_nonneg_right hDsng_le (errS_nonneg hM1 hadm)
      · refine herr.trans ?_
        have hCs : C_sng ≤ C_ind := (le_max_left _ _).trans (le_max_right _ _)
        have he1 : ρ ^ (-(P.δ / 20)) ≤ errS (P.δ / 20) [ρ] + errS (P.δ / 4) ([ρ].drop 1) + Real.exp (-(M ^ (1 / 20 : ℝ))) := by
          dsimp only [List.drop]
          simp only [errS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          linarith [Real.exp_pos (-(M ^ (1 / 20 : ℝ)))]
        have hexp1 : 1 ≤ Real.exp (D_tot * errS (P.δ / 4) [ρ]) :=
          Real.one_le_exp (mul_nonneg hDtot0 (errS_nonneg hM1 hadm))
        calc C_sng * ρ ^ (-(P.δ / 20)) * q
            ≤ C_ind * (errS (P.δ / 20) [ρ] + errS (P.δ / 4) ([ρ].drop 1) + Real.exp (-(M ^ (1 / 20 : ℝ)))) * 1 * q := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right (mul_le_mul hCs he1 (Real.rpow_nonneg hρ0.le _) (by positivity)) hq0
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 (by
              have := errS_nonneg (a := P.δ / 20) hM1 hadm
              dsimp only [List.drop]
              have := errS_nonneg (a := P.δ / 4) hM1 hadm.2.2.2
              positivity)) hq0
    · -- Case 3: `ρ :: σ₁ :: rest'`
      let rest := σ₁ :: rest'
      set E_ih : ℝ := C_ind * (errS (P.δ / 20) rest + errS (P.δ / 4) (rest.drop 1) + Real.exp (-(M ^ (1 / 20 : ℝ))))
      have hEih0 : 0 ≤ E_ih := by
        have e1 := errS_nonneg (a := P.δ / 20) hM1 hadm.2.2.2
        have e2 := errS_nonneg (a := P.δ / 4) hM1 hadm.2.2.2.2.2.2
        have e3 := (Real.exp_pos (-(M ^ (1 / 20 : ℝ)))).le
        exact mul_nonneg (by positivity) (by simp only [rest]; dsimp only [List.drop]; linarith)
      obtain ⟨σ, N, G, F, hMσ, hσσ₁, hσ_exp, hNk, hnbhd, hG0, hGq, hF, herr⟩ :=
        h_st3 M hM_st3 ρ σ₁ rest' I B X₀ hB hadm v Y' q E_ih hY'0 hEih0 hY' hv_emp hv
          (fun B' hBalls' u₁ Y₁ q₁ hY₁0 hY₁ hu₁_emp hu₁_st => by
            obtain ⟨σ', N_r, G_r, F_r, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
              ih rest.length (by rw [← hn]; simp [rest]) rest rfl I.split B' (C₃ * ρ) hBalls' hadm.2.2.2
                u₁ Y₁ q₁ hY₁0 hY₁ hu₁_emp hu₁_st
            exact ⟨σ', N_r, G_r, F_r, a1, a2 σ₁ rest' rfl, a3, a4, a5 σ₁ rest' rfl, a6, a7, a8, a9⟩)
      have hσ₁_ρ : σ₁ ≤ ρ := by
        have hσ₁1 : 1 ≤ σ₁ := hM1.trans ((le_self_pow₀ hM1 (by norm_num)).trans hadm.2.2.2.1)
        exact (le_self_pow₀ hσ₁1 (by norm_num)).trans (hadm.2.1 σ₁ List.mem_cons_self)
      refine ⟨σ, N, G, F, hMσ, ?_, hσ_exp, hNk, ?_, hG0, hGq, hF, ?_⟩
      · intro ρ' _ heq; obtain ⟨rfl, _⟩ := List.cons.inj heq; exact hσσ₁.trans hσ₁_ρ
      · intro ρ' _ heq; obtain ⟨rfl, _⟩ := List.cons.inj heq; exact hnbhd
      · refine herr.trans ?_
        have hC3 : C_st3 ≤ C_ind := (le_max_right _ _).trans (le_max_right _ _)
        have hρ0 : 0 ≤ ρ := (sq_nonneg M).trans hadm.1
        have hσ₁0 : 0 ≤ σ₁ := (sq_nonneg M).trans hadm.2.2.2.1
        have hsum_pos : 0 ≤ ρ ^ (-(P.δ / 20)) + σ₁ ^ (-(P.δ / 4)) :=
          add_nonneg (Real.rpow_nonneg hρ0 _) (Real.rpow_nonneg hσ₁0 _)
        have hexp1 : 1 ≤ Real.exp (D_tot * errS (P.δ / 4) (ρ :: rest)) :=
          Real.one_le_exp (mul_nonneg hDtot0 (errS_nonneg hM1 hadm))
        have hfirst : C_st3 * (ρ ^ (-(P.δ / 20)) + σ₁ ^ (-(P.δ / 4))) * q ≤
            C_ind * (ρ ^ (-(P.δ / 20)) + σ₁ ^ (-(P.δ / 4))) * Real.exp (D_tot * errS (P.δ / 4) (ρ :: rest)) * q := by
          calc C_st3 * (ρ ^ (-(P.δ / 20)) + σ₁ ^ (-(P.δ / 4))) * q
              ≤ C_ind * (ρ ^ (-(P.δ / 20)) + σ₁ ^ (-(P.δ / 4))) * 1 * q := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 hsum_pos) hq0
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 (by positivity)) hq0
        refine (add_le_add hfirst le_rfl).trans_eq ?_
        simp only [E_ih, rest]
        dsimp only [List.drop]
        simp only [errS, List.map_cons, List.sum_cons]
        ring

/-! ### Empty-factor components and `LocFam` combination -/

open Classical in
theorem exists_emp_family {I : Idx} {q : ℝ} (_hq0 : 0 ≤ q) (u_emp : T.Fam I)
    (hu_norm : ‖u_emp‖ ≤ 4 * q) (_hu_ne : ∀ w, Nonempty (I.ι w) → u_emp w = 0) :
    ∃ V_emp : T.Fam (posI I),
      (∀ x : (posI I).W, V_emp x = if IsEmpty (I.ι x.1) then u_emp x.1 else 0) ∧
      ‖V_emp‖ ≤ 4 * q ∧
      (∀ x : (posI I).W, T.Occupied (V_emp x)) ∧
      (∀ x : (posI I).W, EnergiesIn (T.stepH (I.ι x.1)) (Set.Iic (2 * P.Y)) (V_emp x)) ∧
      (∀ (A : Reg (posI I)) (x : (posI I).W), Em.emb _ (V_emp x) - S.KE ω (A x) (Em.emb _ (V_emp x)) = 0) := by
  classical
  let v_fn : ∀ x : (posI I).W, T.HH (I.ι x.1) := fun x => if IsEmpty (I.ι x.1) then u_emp x.1 else 0
  have hv_sq : OG.SqLe (fun x => ‖v_fn x‖) ‖u_emp‖ := by
    refine ⟨norm_nonneg u_emp, fun s => ?_⟩
    let s' : Finset (posI I).W := s.filter fun x => IsEmpty (I.ι x.1)
    have hinj : Set.InjOn (Sigma.fst : (posI I).W → I.W) (s' : Set (posI I).W) := by
      rintro ⟨w₁, z₁⟩ h₁ ⟨w₂, z₂⟩ _ hw
      change w₁ = w₂ at hw
      subst hw
      have hemp : IsEmpty (I.ι w₁) := (Finset.mem_filter.1 h₁).2
      exact congrArg (Sigma.mk w₁) (funext fun i => (hemp.false i).elim)
    calc ∑ x ∈ s, ‖v_fn x‖ ^ 2
        = ∑ x ∈ s', ‖u_emp x.1‖ ^ 2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [v_fn]
            split_ifs <;> simp
      _ = ∑ w ∈ s'.image Sigma.fst, ‖u_emp w‖ ^ 2 := (Finset.sum_image (f := fun w => ‖u_emp w‖ ^ 2) hinj).symm
      _ ≤ ‖u_emp‖ ^ 2 := (OG.sqLe_norm u_emp).2 _
  obtain ⟨V_emp, hV⟩ := OG.exists_fam v_fn hv_sq
  have hV_norm : ‖V_emp‖ ≤ 4 * q :=
    (OG.norm_le_of_sqLe (hv_sq.mono (fun x => ⟨norm_nonneg _, by rw [hV x]⟩) le_rfl)).trans hu_norm
  have hPY0 : 0 ≤ 2 * P.Y := by have := P.m_pos.trans_le P.Y_large; positivity
  refine ⟨V_emp, hV, hV_norm, fun x => ?_, fun x => ?_, fun A x => ?_⟩
  · change (T.occ : T.HH (I.ι x.1) →L[ℂ] T.HH (I.ι x.1)) (V_emp x) = V_emp x
    rw [hV x]; simp only [v_fn]
    split_ifs with hemp
    · have : IsEmpty (I.ι x.1) := hemp
      exact Steps.empty_occ (u_emp x.1)
    · exact map_zero _
  · rw [hV x]; simp only [v_fn]
    split_ifs with hemp
    · have : IsEmpty (I.ι x.1) := hemp
      exact Steps.empty_energies hPY0 (u_emp x.1)
    · intro g _ _
      exact map_zero _
  · rw [hV x]; simp only [v_fn]
    split_ifs with hemp
    · have : IsEmpty (I.ι x.1) := hemp
      rw [Steps.empty_local (Em := Em) (A x) (u_emp x.1), sub_self]
    · simp

theorem locFam_add_emp {I : Idx} {σ R q c_loc C₂ : ℝ} {V_ne V_emp : T.Fam (posI I)}
    (hq0 : 0 ≤ q) (hC₂6 : 6 ≤ C₂)
    (h_ne : LocFam Em σ R (2 * q) c_loc (2 * P.Y) V_ne)
    (h_emp_norm : ‖V_emp‖ ≤ 4 * q)
    (h_emp_occ : ∀ x : (posI I).W, T.Occupied (V_emp x))
    (h_emp_en : ∀ x : (posI I).W, EnergiesIn (T.stepH (I.ι x.1)) (Set.Iic (2 * P.Y)) (V_emp x))
    (h_emp_loc : ∀ (A : Reg (posI I)) (x : (posI I).W), Em.emb _ (V_emp x) - S.KE ω (A x) (Em.emb _ (V_emp x)) = 0) :
    LocFam Em σ R (C₂ * q) c_loc (2 * P.Y) (V_ne + V_emp) := by
  have h2C : 2 * q ≤ C₂ * q := mul_le_mul_of_nonneg_right (by linarith only [hC₂6]) hq0
  have h6C : 6 * q ≤ C₂ * q := mul_le_mul_of_nonneg_right hC₂6 hq0
  have htail_eq : ∀ s : ℝ, ∀ x : (posI I).W,
      Em.emb _ ((V_ne + V_emp) x) - S.KE ω (posReg I σ (R + s) x) (Em.emb _ ((V_ne + V_emp) x)) =
      Em.emb _ (V_ne x) - S.KE ω (posReg I σ (R + s) x) (Em.emb _ (V_ne x)) := fun s x => by
    change Em.emb _ (V_ne x + V_emp x) - S.KE ω (posReg I σ (R + s) x) (Em.emb _ (V_ne x + V_emp x)) = _
    have e : Em.emb _ (V_ne x + V_emp x) - S.KE ω (posReg I σ (R + s) x) (Em.emb _ (V_ne x + V_emp x)) =
        (Em.emb _ (V_ne x) - S.KE ω (posReg I σ (R + s) x) (Em.emb _ (V_ne x))) +
        (Em.emb _ (V_emp x) - S.KE ω (posReg I σ (R + s) x) (Em.emb _ (V_emp x))) := by
      simp only [map_add]; abel
    rw [e, h_emp_loc (posReg I σ (R + s)) x, add_zero]
  refine ⟨by positivity, ?_, fun x => ?_, fun x => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · calc ‖V_ne + V_emp‖ ≤ ‖V_ne‖ + ‖V_emp‖ := norm_add_le _ _
      _ ≤ 2 * q + 4 * q := add_le_add h_ne.norm h_emp_norm
      _ = 6 * q := by ring
      _ ≤ C₂ * q := h6C
  · change (T.occ : T.HH (I.ι x.1) →L[ℂ] T.HH (I.ι x.1)) (V_ne x + V_emp x) = V_ne x + V_emp x
    rw [map_add, h_ne.occupied x, h_emp_occ x]
  · intro g hg h0
    change cfc g (T.stepH (I.ι x.1)) (V_ne x + V_emp x) = 0
    rw [map_add, h_ne.energy x g hg h0, h_emp_en x g hg h0, add_zero]
  · simpa only [htail_eq s] using h_ne.summable s hs
  · unfold tailSq
    simp_rw [htail_eq s]
    exact (h_ne.tail s hs).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right h2C (Real.exp_pos _).le) 2)

/-! ### `atTop` inner-product pairing estimate via Bessel -/

open Classical in
set_option maxHeartbeats 400000 in
theorem weak_pairing_atTop {b₁ Λ₁ C₃ σ A_bes ε q : ℝ} {φ₁ : ℝ → ℝ}
    (hφ₁ : Cutoff T (9 / 16 * P.Y) b₁ Λ₁ φ₁) (hA_bes : 1 ≤ A_bes)
    (hbes : ∀ (ι : Type) [Fintype ι] (K_fin : Finset (ι → ℤ × ℤ)) (g : (ι → ℤ × ℤ) → S.KK ω ι),
      ‖∑ u ∈ K_fin, atom Em φ₁ C₃ σ u (g u)‖ ^ 2 ≤ A_bes * ∑ u ∈ K_fin, ‖g u‖ ^ 2)
    (hε : 0 < ε) (hq0 : 0 ≤ q)
    {I : Idx} {u_ne u_emp F_ne : T.Fam I}
    {N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)} {G : KFam S ω (un I)}
    {V_emp : T.Fam (posI I)}
    (hu_err : ‖u_ne - F_ne‖ ≤ (ε / 4) * q)
    (hG0 : ∀ w z, z ∉ N w → G ⟨w, z⟩ = 0)
    (hG_norm : ‖G‖ ≤ 2 * q)
    (hF_sum : IsSum N (atomF Em hφ₁ C₃ σ I G) F_ne)
    (hu_emp_ne : ∀ w, Nonempty (I.ι w) → u_emp w = 0)
    (hVemp_apply : ∀ x : (posI I).W, V_emp x = if IsEmpty (I.ι x.1) then u_emp x.1 else 0)
    (hVemp_norm : ‖V_emp‖ ≤ 4 * q) :
    let V : T.Fam (posI I) := atomF Em hφ₁ C₃ σ I G + V_emp
    ∀ b : T.Fam I, ∀ᶠ F : Finset (posI I).W in atTop,
      ‖⟪b, u_ne + u_emp⟫_ℂ - ∑ x ∈ F, ⟪(b x.1 : T.HH (I.ι x.1)), V x⟫_ℂ‖ ≤ ε * q * ‖b‖ := by
  classical
  intro V b
  let V_ne : T.Fam (posI I) := atomF Em hφ₁ C₃ σ I G
  have hVne0 : ∀ w z, z ∉ N w → V_ne ⟨w, z⟩ = 0 := fun w z hz => by
    change atom Em φ₁ C₃ σ z (G ⟨w, z⟩) = 0
    rw [hG0 w z hz, map_zero]
  by_cases hqb : q = 0 ∨ b = 0
  · refine Eventually.of_forall fun F => ?_
    rcases hqb with rfl | rfl
    · have hu_ne0 : u_ne = F_ne := sub_eq_zero.1 (norm_le_zero_iff.1 (hu_err.trans (by simp)))
      have hG_z : G = 0 := norm_le_zero_iff.1 (hG_norm.trans (by simp))
      have hVne_z : V_ne = 0 := by simp [V_ne, hG_z]
      have hFne_z : F_ne = 0 := lp.ext (funext fun w => by
        rw [hF_sum w]
        change ∑ z ∈ N w, V_ne ⟨w, z⟩ = (0 : T.Fam I) w
        rw [hVne_z]; simp)
      have hVemp_z : V_emp = 0 := norm_le_zero_iff.1 (hVemp_norm.trans (by simp))
      have hu_emp_z : u_emp = 0 := lp.ext (funext fun w => by
        by_cases hemp : IsEmpty (I.ι w)
        · have hx := hVemp_apply ⟨w, fun _ => (0, 0)⟩
          rw [hVemp_z] at hx
          simpa [hemp] using hx.symm
        · exact hu_emp_ne w (not_isEmpty_iff.1 hemp))
      have hV_z : V = 0 := by change V_ne + V_emp = 0; rw [hVne_z, hVemp_z, add_zero]
      rw [hu_ne0, hFne_z, hu_emp_z, hV_z]; simp
    · simp
  have hq_ne : q ≠ 0 := fun h => hqb (Or.inl h)
  have hb_ne : b ≠ 0 := fun h => hqb (Or.inr h)
  have hq_pos : 0 < q := lt_of_le_of_ne hq0 hq_ne.symm
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.2 hb_ne
  have hA_bes0 : 0 ≤ A_bes := by linarith only [hA_bes]
  -- Choose finite set `S : Finset I.W` capturing `F_ne`, `u_emp`, and `b`'s tail
  set δ₁ : ℝ := (ε / 4) * q * ‖b‖
  have hδ₁_pos : 0 < δ₁ := by positivity
  set η : ℝ := ε / (8 * (Real.sqrt A_bes + 2))
  have hη_pos : 0 < η := by
    have : 0 ≤ Real.sqrt A_bes := Real.sqrt_nonneg _
    positivity
  have hs_F : HasSum (fun w : I.W => ⟪(b w : T.HH (I.ι w)), (F_ne w : T.HH (I.ι w))⟫_ℂ) ⟪b, F_ne⟫_ℂ :=
    (lp.summable_inner b F_ne).hasSum
  have hs_E : HasSum (fun w : I.W => ⟪(b w : T.HH (I.ι w)), (u_emp w : T.HH (I.ι w))⟫_ℂ) ⟪b, u_emp⟫_ℂ :=
    (lp.summable_inner b u_emp).hasSum
  have hs_B : Summable (fun w : I.W => ‖b w‖ ^ 2) :=
    ((OG.sqLe_iff_tsum (fun w => norm_nonneg (b w)) (norm_nonneg b)).1 (OG.sqLe_norm b)).1
  obtain ⟨S₁, hS₁⟩ := Metric.tendsto_atTop.1 hs_F δ₁ hδ₁_pos
  obtain ⟨S₂, hS₂⟩ := Metric.tendsto_atTop.1 hs_E δ₁ hδ₁_pos
  obtain ⟨S₃, hS₃⟩ := Metric.tendsto_atTop.1 hs_B.hasSum ((η * ‖b‖) ^ 2) (by positivity)
  let S : Finset I.W := S₁ ∪ S₂ ∪ S₃
  have hS_F : ‖⟪b, F_ne⟫_ℂ - ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (F_ne w : T.HH (I.ι w))⟫_ℂ‖ ≤ δ₁ := by
    have := (hS₁ S (Finset.subset_union_left.trans Finset.subset_union_left)).le
    rwa [dist_comm, dist_eq_norm] at this
  have hS_E : ‖⟪b, u_emp⟫_ℂ - ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (u_emp w : T.HH (I.ι w))⟫_ℂ‖ ≤ δ₁ := by
    have := (hS₂ S (Finset.subset_union_right.trans Finset.subset_union_left)).le
    rwa [dist_comm, dist_eq_norm] at this
  have hS_B : ∀ T_fin : Finset I.W, Disjoint T_fin S → ∑ w ∈ T_fin, ‖b w‖ ^ 2 ≤ (η * ‖b‖) ^ 2 := fun T_fin hdisj => by
    have h1 := (hS₃ S Finset.subset_union_right).le
    rw [Real.dist_eq] at h1
    have h2 : ∑' w, ‖b w‖ ^ 2 - ∑ w ∈ S, ‖b w‖ ^ 2 ≤ (η * ‖b‖) ^ 2 := (le_abs_self _).trans (by rwa [abs_sub_comm] at h1)
    have h3 : ∑ w ∈ T_fin, ‖b w‖ ^ 2 + ∑ w ∈ S, ‖b w‖ ^ 2 ≤ ∑' w, ‖b w‖ ^ 2 := by
      rw [← Finset.sum_union hdisj]
      exact hs_B.sum_le_tsum _ fun _ _ => sq_nonneg _
    linarith only [h2, h3]
  -- Threshold finset `F₀ : Finset (posI I).W` using `e_zero w = ⟨w, fun _ => (0, 0)⟩`
  let e_zero : I.W ↪ (posI I).W := ⟨fun w => ⟨w, fun _ => (0, 0)⟩, fun w₁ w₂ h => (Sigma.mk.inj_iff.1 h).1⟩
  let F₀ : Finset (posI I).W := S.sigma N ∪ S.map e_zero
  refine eventually_atTop.2 ⟨F₀, fun F hF₀ => ?_⟩
  let F_in : Finset (posI I).W := F.filter fun x => x.1 ∈ S
  let F_out : Finset (posI I).W := F.filter fun x => x.1 ∉ S
  have hF_split : ∀ g : (posI I).W → ℂ, ∑ x ∈ F, g x = ∑ x ∈ F_in, g x + ∑ x ∈ F_out, g x := fun g =>
    (Finset.sum_filter_add_sum_filter_not F (fun x => x.1 ∈ S) g).symm
  -- 1. `F_in` sums equal the `S` sums
  have hFin_ne : ∑ x ∈ F_in, ⟪(b x.1 : T.HH (I.ι x.1)), V_ne x⟫_ℂ =
      ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (F_ne w : T.HH (I.ι w))⟫_ℂ := by
    have hsub : S.sigma N ⊆ F_in := fun x hx =>
      Finset.mem_filter.2 ⟨hF₀ (Finset.mem_union_left _ hx), (Finset.mem_sigma.1 hx).1⟩
    have heq1 : ∑ x ∈ F_in, ⟪(b x.1 : T.HH (I.ι x.1)), V_ne x⟫_ℂ =
        ∑ x ∈ S.sigma N, ⟪(b x.1 : T.HH (I.ι x.1)), V_ne x⟫_ℂ :=
      (Finset.sum_subset hsub fun ⟨w, z⟩ hxin hxnot => by
        have hw : w ∈ S := (Finset.mem_filter.1 hxin).2
        have hz : z ∉ N w := fun hz => hxnot (Finset.mem_sigma.2 ⟨hw, hz⟩)
        rw [hVne0 w z hz, inner_zero_right]).symm
    rw [heq1, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hF_sum w, inner_sum]
  have hFin_emp : ∑ x ∈ F_in, ⟪(b x.1 : T.HH (I.ι x.1)), V_emp x⟫_ℂ =
      ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (u_emp w : T.HH (I.ι w))⟫_ℂ := by
    have hsub : S.map e_zero ⊆ F_in := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_filter.2 ⟨hF₀ (Finset.mem_union_right _ hx), hw⟩
    have heq1 : ∑ x ∈ F_in, ⟪(b x.1 : T.HH (I.ι x.1)), V_emp x⟫_ℂ =
        ∑ x ∈ S.map e_zero, ⟪(b x.1 : T.HH (I.ι x.1)), V_emp x⟫_ℂ :=
      (Finset.sum_subset hsub fun ⟨w, z⟩ hxin hxnot => by
        have hwS : w ∈ S := (Finset.mem_filter.1 hxin).2
        by_cases hemp : IsEmpty (I.ι w)
        · exfalso
          have hz_eq : z = (fun _ => (0, 0)) := funext fun i => (hemp.false i).elim
          subst hz_eq
          exact hxnot (Finset.mem_map.2 ⟨w, hwS, rfl⟩)
        · rw [hVemp_apply ⟨w, z⟩]; simp [hemp]).symm
    rw [heq1, Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ => ?_
    change ⟪(b w : T.HH (I.ι w)), V_emp ⟨w, fun _ => (0, 0)⟩⟫_ℂ = _
    rw [hVemp_apply ⟨w, fun _ => (0, 0)⟩]
    by_cases hemp : IsEmpty (I.ι w)
    · simp [hemp]
    · simp [hemp, hu_emp_ne w (not_isEmpty_iff.1 hemp)]
  -- 2. `F_out` bounds via Bessel and Cauchy-Schwarz
  let T_fin : Finset I.W := F_out.image Sigma.fst
  have hdisj_TS : Disjoint T_fin S := Finset.disjoint_left.2 fun w hwT hwS => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hwT
    exact (Finset.mem_filter.1 hx).2 hwS
  have hb_T : ∑ w ∈ T_fin, ‖b w‖ ^ 2 ≤ (η * ‖b‖) ^ 2 := hS_B T_fin hdisj_TS
  have hFout_ne : ‖∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_ne x⟫_ℂ‖ ≤ 2 * Real.sqrt A_bes * η * q * ‖b‖ := by
    let K_out : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ) := fun w => (N w).filter fun z => (⟨w, z⟩ : (posI I).W) ∈ F_out
    obtain ⟨F_Kout, hFK_sum, hFK_norm⟩ := exists_sum Em hφ₁ hA_bes0 hbes K_out G
    have hsub_K : T_fin.sigma K_out ⊆ F_out := fun ⟨w, z⟩ hx => (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2
    have heq1 : ∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_ne x⟫_ℂ =
        ∑ w ∈ T_fin, ⟪(b w : T.HH (I.ι w)), F_Kout w⟫_ℂ := by
      have e : ∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_ne x⟫_ℂ =
          ∑ x ∈ T_fin.sigma K_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_ne x⟫_ℂ :=
        (Finset.sum_subset hsub_K fun ⟨w, z⟩ hxout hxnot => by
          have hwT : w ∈ T_fin := Finset.mem_image_of_mem Sigma.fst hxout
          have hz : z ∉ N w := fun hzN => hxnot (Finset.mem_sigma.2 ⟨hwT, Finset.mem_filter.2 ⟨hzN, hxout⟩⟩)
          rw [hVne0 w z hz, inner_zero_right]).symm
      rw [e, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hFK_sum w, inner_sum]
    rw [heq1]
    have h1 : ‖∑ w ∈ T_fin, ⟪(b w : T.HH (I.ι w)), F_Kout w⟫_ℂ‖ ≤ ∑ w ∈ T_fin, ‖b w‖ * ‖F_Kout w‖ :=
      (norm_sum_le T_fin _).trans (Finset.sum_le_sum fun w _ => norm_inner_le_norm _ _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq T_fin (fun w => ‖b w‖) (fun w => ‖F_Kout w‖)
    have hFK_le : ‖F_Kout‖ ≤ 2 * Real.sqrt A_bes * q :=
      (hFK_norm.trans (mul_le_mul_of_nonneg_left hG_norm (Real.sqrt_nonneg _))).trans_eq (by ring)
    have hbes_T : ∑ w ∈ T_fin, ‖F_Kout w‖ ^ 2 ≤ (2 * Real.sqrt A_bes * q) ^ 2 :=
      ((OG.sqLe_norm F_Kout).2 T_fin).trans (pow_le_pow_left₀ (norm_nonneg _) hFK_le 2)
    have hsq : ‖∑ w ∈ T_fin, ⟪(b w : T.HH (I.ι w)), F_Kout w⟫_ℂ‖ ^ 2 ≤
        (2 * Real.sqrt A_bes * η * q * ‖b‖) ^ 2 := by
      calc _ ≤ (∑ w ∈ T_fin, ‖b w‖ ^ 2) * (∑ w ∈ T_fin, ‖F_Kout w‖ ^ 2) :=
            (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
        _ ≤ (η * ‖b‖) ^ 2 * (2 * Real.sqrt A_bes * q) ^ 2 :=
            mul_le_mul hb_T hbes_T (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = (2 * Real.sqrt A_bes * η * q * ‖b‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hFout_emp : ‖∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_emp x⟫_ℂ‖ ≤ 4 * η * q * ‖b‖ := by
    let T_emp : Finset I.W := T_fin.filter fun w => e_zero w ∈ F_out ∧ IsEmpty (I.ι w)
    have hsub_E : T_emp.map e_zero ⊆ F_out := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hw).2.1
    have heq1 : ∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_emp x⟫_ℂ =
        ∑ w ∈ T_emp, ⟪(b w : T.HH (I.ι w)), V_emp (e_zero w)⟫_ℂ := by
      have e : ∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_emp x⟫_ℂ =
          ∑ x ∈ T_emp.map e_zero, ⟪(b x.1 : T.HH (I.ι x.1)), V_emp x⟫_ℂ :=
        (Finset.sum_subset hsub_E fun ⟨w, z⟩ hxout hxnot => by
          by_cases hemp : IsEmpty (I.ι w)
          · exfalso
            have hz_eq : z = (fun _ => (0, 0)) := funext fun i => (hemp.false i).elim
            subst hz_eq
            have hwT : w ∈ T_fin := Finset.mem_image_of_mem Sigma.fst hxout
            exact hxnot (Finset.mem_map.2 ⟨w, Finset.mem_filter.2 ⟨hwT, hxout, hemp⟩, rfl⟩)
          · rw [hVemp_apply ⟨w, z⟩]; simp [hemp]).symm
      rw [e, Finset.sum_map]; rfl
    rw [heq1]
    have h1 : ‖∑ w ∈ T_emp, ⟪(b w : T.HH (I.ι w)), V_emp (e_zero w)⟫_ℂ‖ ≤
        ∑ w ∈ T_emp, ‖b w‖ * ‖V_emp (e_zero w)‖ := by
      refine (norm_sum_le T_emp _).trans (Finset.sum_le_sum fun w _ => norm_inner_le_norm _ _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq T_emp (fun w => ‖b w‖) (fun w => ‖V_emp (e_zero w)‖)
    have hb_Te : ∑ w ∈ T_emp, ‖b w‖ ^ 2 ≤ (η * ‖b‖) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => (Finset.mem_filter.1 hw).1) fun _ _ _ => sq_nonneg _).trans hb_T
    have hV_Te : ∑ w ∈ T_emp, ‖V_emp (e_zero w)‖ ^ 2 ≤ (4 * q) ^ 2 := by
      have hs := (OG.sqLe_norm V_emp).2 (T_emp.map e_zero)
      rw [Finset.sum_map] at hs
      exact hs.trans (pow_le_pow_left₀ (norm_nonneg _) hVemp_norm 2)
    have hsq : ‖∑ w ∈ T_emp, ⟪(b w : T.HH (I.ι w)), V_emp (e_zero w)⟫_ℂ‖ ^ 2 ≤ (4 * η * q * ‖b‖) ^ 2 := by
      calc _ ≤ (∑ w ∈ T_emp, ‖b w‖ ^ 2) * (∑ w ∈ T_emp, ‖V_emp (e_zero w)‖ ^ 2) :=
            (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
        _ ≤ (η * ‖b‖) ^ 2 * (4 * q) ^ 2 :=
            mul_le_mul hb_Te hV_Te (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = (4 * η * q * ‖b‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  -- 3. Combine all four pieces
  have hsum_V : ∑ x ∈ F, ⟪(b x.1 : T.HH (I.ι x.1)), V x⟫_ℂ =
      ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (F_ne w : T.HH (I.ι w))⟫_ℂ +
      ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (u_emp w : T.HH (I.ι w))⟫_ℂ +
      ∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_ne x⟫_ℂ +
      ∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_emp x⟫_ℂ := by
    have e1 : ∀ x : (posI I).W, ⟪(b x.1 : T.HH (I.ι x.1)), V x⟫_ℂ =
        ⟪(b x.1 : T.HH (I.ι x.1)), V_ne x⟫_ℂ + ⟪(b x.1 : T.HH (I.ι x.1)), V_emp x⟫_ℂ := fun x =>
      inner_add_right _ (V_ne x) (V_emp x)
    simp_rw [e1, Finset.sum_add_distrib, hF_split, hFin_ne, hFin_emp]
    ring
  have hdecomp : ⟪b, u_ne + u_emp⟫_ℂ - ∑ x ∈ F, ⟪(b x.1 : T.HH (I.ι x.1)), V x⟫_ℂ =
      ⟪b, u_ne - F_ne⟫_ℂ +
      (⟪b, F_ne⟫_ℂ - ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (F_ne w : T.HH (I.ι w))⟫_ℂ) +
      (⟪b, u_emp⟫_ℂ - ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (u_emp w : T.HH (I.ι w))⟫_ℂ) -
      ∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_ne x⟫_ℂ -
      ∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_emp x⟫_ℂ := by
    rw [hsum_V, inner_add_right, inner_sub_right]; ring
  rw [hdecomp]
  have n1 : ‖⟪b, u_ne - F_ne⟫_ℂ‖ ≤ δ₁ := by
    refine (norm_inner_le_norm b (u_ne - F_ne)).trans ?_
    calc ‖b‖ * ‖u_ne - F_ne‖ ≤ ‖b‖ * ((ε / 4) * q) := mul_le_mul_of_nonneg_left hu_err (norm_nonneg b)
      _ = δ₁ := by simp only [δ₁]; ring
  have h_out_sum : 2 * Real.sqrt A_bes * η * q * ‖b‖ + 4 * η * q * ‖b‖ = δ₁ := by
    have hne0 : Real.sqrt A_bes + 2 ≠ 0 := by have := Real.sqrt_nonneg A_bes; positivity
    simp only [η, δ₁]
    field_simp
    ring
  have htri : ‖⟪b, u_ne - F_ne⟫_ℂ +
        (⟪b, F_ne⟫_ℂ - ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (F_ne w : T.HH (I.ι w))⟫_ℂ) +
        (⟪b, u_emp⟫_ℂ - ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (u_emp w : T.HH (I.ι w))⟫_ℂ) -
        ∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_ne x⟫_ℂ -
        ∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_emp x⟫_ℂ‖ ≤
      ‖⟪b, u_ne - F_ne⟫_ℂ‖ +
      ‖⟪b, F_ne⟫_ℂ - ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (F_ne w : T.HH (I.ι w))⟫_ℂ‖ +
      ‖⟪b, u_emp⟫_ℂ - ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (u_emp w : T.HH (I.ι w))⟫_ℂ‖ +
      ‖∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_ne x⟫_ℂ‖ +
      ‖∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_emp x⟫_ℂ‖ := by
    set a1 := ⟪b, u_ne - F_ne⟫_ℂ
    set a2 := ⟪b, F_ne⟫_ℂ - ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (F_ne w : T.HH (I.ι w))⟫_ℂ
    set a3 := ⟪b, u_emp⟫_ℂ - ∑ w ∈ S, ⟪(b w : T.HH (I.ι w)), (u_emp w : T.HH (I.ι w))⟫_ℂ
    set a4 := ∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_ne x⟫_ℂ
    set a5 := ∑ x ∈ F_out, ⟪(b x.1 : T.HH (I.ι x.1)), V_emp x⟫_ℂ
    have t1 := norm_sub_le (a1 + a2 + a3 - a4) a5
    have t2 := norm_sub_le (a1 + a2 + a3) a4
    have t3 := norm_add_le (a1 + a2) a3
    have t4 := norm_add_le a1 a2
    linarith only [t1, t2, t3, t4]
  refine htri.trans ?_
  calc _ ≤ δ₁ + δ₁ + δ₁ + 2 * Real.sqrt A_bes * η * q * ‖b‖ + 4 * η * q * ‖b‖ :=
        add_le_add (add_le_add (add_le_add (add_le_add n1 hS_F) hS_E) hFout_ne) hFout_emp
    _ = 3 * δ₁ + (2 * Real.sqrt A_bes * η * q * ‖b‖ + 4 * η * q * ‖b‖) := by ring
    _ = 4 * δ₁ := by rw [h_out_sum]; ring
    _ = ε * q * ‖b‖ := by simp only [δ₁]; ring

/-! ### Proof of `uncut_localized` -/

set_option maxHeartbeats 400000 in
/-- Complete proof of `uncut_localized`. -/
theorem uncut_localized_proof (𝒞 : Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) :
    ∃ C₂ c₂ : ℝ, 0 ≤ C₂ ∧ 0 < c₂ ∧ ∀ ε > 0, ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M ≥ M₀,
      ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X₀ : ℝ), InBalls X₀ B → Adm C₃ M ρs X₀ →
        ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (logS ρs) * Y' ≤ P.Y / 2 → IsState Em 1 (topS M ρs) Y' q B v →
          ∃ (σ R : ℝ) (V : T.Fam (posI I)), M ≤ σ ∧ 0 ≤ R ∧ R ≤ C₂ * σ ∧ R ≤ C₂ * Real.exp (M ^ (1 / 100 : ℝ)) ∧
            LocFam Em σ R (C₂ * q) c₂ (2 * P.Y) V ∧
            ∀ b : T.Fam I, ∀ᶠ F : Finset (posI I).W in atTop,
              ‖⟪b, 𝒞.back Z C₃ ρs I B (compP T _ (fun j => ¬ isCut (𝒞.orig Z C₃ ρs I B) j) ((𝒞.tower Z C₃ ρs I B).map v))⟫_ℂ -
                ∑ x ∈ F, ⟪(b x.1 : T.HH (I.ι x.1)), V x⟫_ℂ‖ ≤ ε * q * ‖b‖ := by
  classical
  have hC₃1 : 1 ≤ C₃ := by linarith only [hZ.C_ge, hC₃]
  obtain ⟨b₁, Λ₁, φ₁, hφ₁, hb₁⟩ := exists_cutoff_low T (hm ▸ P.Y_large)
  have hb₁2Y : b₁ ≤ 2 * P.Y := hb₁.trans (by linarith [P.m_pos.trans_le P.Y_large])
  obtain ⟨c_loc, σ₀, hc_loc, hσ₀1, hlocFam⟩ := atom_locFam (P := P) Em hIn hω hφ₁ hb₁2Y hC₃1
  obtain ⟨A_bes, R₀_bes, hA_bes, _, hbes⟩ := exists_atoms_le Em hIn hω hφ₁ (by linarith only [hC₃1] : (0 : ℝ) ≤ C₃)
  obtain ⟨L_uf, _, huf⟩ := uncutVec_facts 𝒞 hZ hC₃
  obtain ⟨C_ind, D_err, D_tot, M_ind, hCind0, hDerr0, hDerr_le, hMind3, h_ind⟩ :=
    uncut_list_induction 𝒞 hIn hω hm hZ hC₃ hφ₁ hb₁
  obtain ⟨M_e4, _, hMe4⟩ := errS_le (a := P.δ / 4) (by have := P.δ_pos; positivity)
  obtain ⟨M_e20, _, hMe20⟩ := errS_le (a := P.δ / 20) (by have := P.δ_pos; positivity)
  let C₂ : ℝ := max (C₃ + 1) 6
  refine ⟨C₂, c_loc, by positivity, hc_loc, fun ε hε => ?_⟩
  have hDtot0 : 0 ≤ D_tot := hDerr0.trans hDerr_le
  -- Choose `M₀` so `D_tot * (2 * M ^ (-(P.δ / 4))) ≤ 1 / 2` and total error `≤ ε / 4`
  have h_small_ev : ∀ᶠ M : ℝ in atTop,
      D_tot * (2 * M ^ (-(P.δ / 4))) ≤ 1 / 2 ∧
      2 * C_ind * (2 * M ^ (-(P.δ / 20)) + 2 * M ^ (-(P.δ / 4)) + Real.exp (-(M ^ (1 / 20 : ℝ)))) ≤ ε / 4 := by
    have t1 : Tendsto (fun M : ℝ => D_tot * (2 * M ^ (-(P.δ / 4)))) atTop (nhds (D_tot * (2 * 0))) :=
      ((tendsto_rpow_neg_atTop (by have := P.δ_pos; positivity)).const_mul 2).const_mul D_tot
    rw [mul_zero, mul_zero] at t1
    have t20 : Tendsto (fun M : ℝ => 2 * M ^ (-(P.δ / 20))) atTop (nhds (2 * 0)) :=
      (tendsto_rpow_neg_atTop (by have := P.δ_pos; positivity)).const_mul 2
    have t4 : Tendsto (fun M : ℝ => 2 * M ^ (-(P.δ / 4))) atTop (nhds (2 * 0)) :=
      (tendsto_rpow_neg_atTop (by have := P.δ_pos; positivity)).const_mul 2
    have texp : Tendsto (fun M : ℝ => Real.exp (-(M ^ (1 / 20 : ℝ)))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop (by norm_num)))
    have t2 := ((t20.add t4).add texp).const_mul (2 * C_ind)
    simp only [mul_zero, add_zero] at t2
    exact (t1.eventually (ge_mem_nhds (by norm_num))).and (t2.eventually (ge_mem_nhds (by positivity)))
  obtain ⟨M_sm, hM_sm⟩ := eventually_atTop.1 h_small_ev
  let M₀ : ℝ := max (max M_ind (max σ₀ R₀_bes)) (max L_uf (max M_e4 (max M_e20 M_sm)))
  have hM₀1 : 1 ≤ M₀ := (by linarith only [hMind3] : (1 : ℝ) ≤ M_ind).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨M₀, hM₀1, fun M hM ρs I B X₀ hB hadm v Y' q hY'0 hY' hv => ?_⟩
  have a1 := (le_max_left _ _).trans hM
  have a2 := (le_max_right _ _).trans hM
  have b_ind : M_ind ≤ M := (le_max_left _ _).trans a1
  have b_σ₀ : σ₀ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans a1
  have b_bes : R₀_bes ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans a1
  have b_uf : L_uf ≤ M := (le_max_left _ _).trans a2
  have b_e4 : M_e4 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans a2
  have b_e20 : M_e20 ≤ M := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans a2
  have b_sm : M_sm ≤ M := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans a2
  have hM1 : 1 ≤ M := hM₀1.trans hM
  have hq0 : 0 ≤ q := (norm_nonneg v).trans hv.norm
  obtain ⟨hDtot_half, herr_quarter⟩ := hM_sm M b_sm
  -- Split `v = v_ne + v_emp`
  let v_ne : T.Fam I := compP T I (fun w => Nonempty (I.ι w)) v
  let v_emp : T.Fam I := compP T I (fun w => IsEmpty (I.ι w)) v
  have hv_split : v = v_ne + v_emp := lp.ext (funext fun w => by
    have e : (v_ne + v_emp) w = v_ne w + v_emp w := rfl
    rw [e]
    by_cases hw : Nonempty (I.ι w)
    · have hnemp : ¬ IsEmpty (I.ι w) := not_isEmpty_iff.2 hw
      rw [show v_ne w = v w from compP_pos hw v, show v_emp w = 0 from compP_neg hnemp v, add_zero]
    · have hemp : IsEmpty (I.ι w) := not_nonempty_iff.1 hw
      rw [show v_ne w = 0 from compP_neg hw v, show v_emp w = v w from compP_pos hemp v, zero_add])
  let u_ne : T.Fam I := uncutVec 𝒞 Z C₃ ρs I B v_ne
  let u_emp : T.Fam I := uncutVec 𝒞 Z C₃ ρs I B v_emp
  have hu_split : uncutVec 𝒞 Z C₃ ρs I B v = u_ne + u_emp := by
    simp only [u_ne, u_emp, uncutVec]; rw [hv_split, map_add, map_add, map_add]
  -- Apply `uncut_list_induction` to `v_ne`
  obtain ⟨σ, N, G, F_ne, hMσ, -, hσ_exp, -, -, hG0, hGq, hF_sum, herr_ind⟩ :=
    h_ind M b_ind ρs I B X₀ hB hadm v_ne Y' q hY'0 hY'
      (fun w hemp => compP_neg (not_nonempty_iff.2 hemp) v) (IsState.compP hv _)
  have hσ0 : 0 ≤ σ := (by linarith only [hM1] : (0 : ℝ) ≤ M).trans hMσ
  set R : ℝ := (C₃ + 1) * σ
  have hR0 : 0 ≤ R := by positivity
  have hR_σ : R ≤ C₂ * σ := mul_le_mul_of_nonneg_right (le_max_left _ _) hσ0
  have hR_exp : R ≤ C₂ * Real.exp (M ^ (1 / 100 : ℝ)) :=
    (mul_le_mul_of_nonneg_left hσ_exp (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hexp_Dtot2 : Real.exp (D_tot * errS (P.δ / 4) ρs) ≤ 2 :=
    exp_half_le ((mul_le_mul_of_nonneg_left (hMe4 b_e4 hadm) hDtot0).trans hDtot_half)
  have hG_2q : ‖G‖ ≤ 2 * q := by
    refine hGq.trans (mul_le_mul_of_nonneg_right ?_ hq0)
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hDerr_le (errS_nonneg hM1 hadm))).trans hexp_Dtot2
  have hu_ne_err : ‖u_ne - F_ne‖ ≤ (ε / 4) * q := by
    refine herr_ind.trans ?_
    have he_sum : errS (P.δ / 20) ρs + errS (P.δ / 4) (ρs.drop 1) + Real.exp (-(M ^ (1 / 20 : ℝ))) ≤
        2 * M ^ (-(P.δ / 20)) + 2 * M ^ (-(P.δ / 4)) + Real.exp (-(M ^ (1 / 20 : ℝ))) :=
      add_le_add (add_le_add (hMe20 b_e20 hadm) ((errS_drop_one_le _ hM1 hadm).trans (hMe4 b_e4 hadm))) le_rfl
    have hdrop0 : 0 ≤ errS (P.δ / 4) (ρs.drop 1) := by
      rcases ρs with _ | ⟨_, _⟩
      · simp [errS]
      · dsimp only [List.drop]
        exact errS_nonneg hM1 hadm.2.2.2
    have hsum0 : 0 ≤ errS (P.δ / 20) ρs + errS (P.δ / 4) (ρs.drop 1) + Real.exp (-(M ^ (1 / 20 : ℝ))) :=
      add_nonneg (add_nonneg (errS_nonneg hM1 hadm) hdrop0) (Real.exp_pos _).le
    have h1 : C_ind * (errS (P.δ / 20) ρs + errS (P.δ / 4) (ρs.drop 1) + Real.exp (-(M ^ (1 / 20 : ℝ)))) *
        Real.exp (D_tot * errS (P.δ / 4) ρs) ≤ ε / 4 := by
      calc C_ind * (errS (P.δ / 20) ρs + errS (P.δ / 4) (ρs.drop 1) + Real.exp (-(M ^ (1 / 20 : ℝ)))) *
            Real.exp (D_tot * errS (P.δ / 4) ρs)
          ≤ C_ind * (2 * M ^ (-(P.δ / 20)) + 2 * M ^ (-(P.δ / 4)) + Real.exp (-(M ^ (1 / 20 : ℝ)))) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left he_sum hCind0) hexp_Dtot2 (Real.exp_pos _).le (by positivity)
        _ = 2 * C_ind * (2 * M ^ (-(P.δ / 20)) + 2 * M ^ (-(P.δ / 4)) + Real.exp (-(M ^ (1 / 20 : ℝ)))) := by ring
        _ ≤ ε / 4 := herr_quarter
    exact mul_le_mul_of_nonneg_right h1 hq0
  -- Build `V_ne`, `V_emp`, and `V = V_ne + V_emp`
  let V_ne : T.Fam (posI I) := atomF Em hφ₁ C₃ σ I G
  have hLoc_ne : LocFam Em σ R (2 * q) c_loc (2 * P.Y) V_ne :=
    hlocFam σ (b_σ₀.trans hMσ) I G (2 * q) hG_2q
  obtain ⟨huf_norm, huf_loc⟩ := huf M b_uf ρs I B X₀ hB hadm
  have hu_emp_norm : ‖u_emp‖ ≤ 4 * q :=
    (huf_norm v_emp).trans (mul_le_mul_of_nonneg_left ((norm_compP_le (p := fun w => IsEmpty (I.ι w)) v).trans hv.norm) (by norm_num))
  have hu_emp_ne : ∀ w, Nonempty (I.ι w) → u_emp w = 0 := fun w hne => by
    have h1 := huf_loc v_emp 0 w (compP_neg (not_isEmpty_iff.2 hne) v)
    rwa [show uncutVec 𝒞 Z C₃ ρs I B 0 = 0 by simp [uncutVec]] at h1
  obtain ⟨V_emp, hVemp_apply, hVemp_norm, hVemp_occ, hVemp_en, hVemp_loc⟩ :=
    exists_emp_family hq0 u_emp hu_emp_norm hu_emp_ne
  let V : T.Fam (posI I) := V_ne + V_emp
  have hLoc_V : LocFam Em σ R (C₂ * q) c_loc (2 * P.Y) V :=
    locFam_add_emp hq0 (le_max_right _ _) hLoc_ne hVemp_norm hVemp_occ hVemp_en hVemp_loc
  refine ⟨σ, R, V, hMσ, hR0, hR_σ, hR_exp, hLoc_V, ?_⟩
  change ∀ b : T.Fam I, ∀ᶠ F : Finset (posI I).W in atTop,
    ‖⟪b, uncutVec 𝒞 Z C₃ ρs I B v⟫_ℂ - ∑ x ∈ F, ⟪(b x.1 : T.HH (I.ι x.1)), V x⟫_ℂ‖ ≤ ε * q * ‖b‖
  rw [hu_split]
  exact weak_pairing_atTop hφ₁ hA_bes (fun ι _ => hbes ι σ (b_bes.trans hMσ)) hε hq0
    hu_ne_err hG0 hG_2q hF_sum hu_emp_ne hVemp_apply hVemp_norm

end

end IsingCompleteness.Fin6
