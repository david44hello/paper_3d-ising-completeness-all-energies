-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ApproxDefs

/-!
# Commutators with small boosts, for symbols between two families

`Calculus.boost_comm` is for symbols from a family to itself. A symbol from the factors `ι` to the factors `κ` is one entry of a symbol of the family with the two components `ι` and `κ`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutBoost
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-! ### One entry of a symbol -/

section entry
variable {J : Idx}

open Classical in
/-- The symbol with one entry `X`, from the component `a` to the component `b`. -/
noncomputable def entry (a b : J.W) (X : Sym (Idx.single (J.ι a)) (Idx.single (J.ι b))) : Sym J J :=
  fun w z n o t l => if h : a = w ∧ b = z then X () () n (fun c => h.1.symm ▸ o c) (fun c => h.2.symm ▸ t c) l else 0

variable {a b : J.W} {X : Sym (Idx.single (J.ι a)) (Idx.single (J.ι b))}

lemma entry_self (n : ℕ) (o : Fin n → J.ι a) (t : Fin n → J.ι b) : entry a b X a b n o t = X () () n o t := by
  funext l
  unfold entry
  rw [dite_eq_left ⟨rfl, rfl⟩]

lemma entry_ne {w z : J.W} (h : ¬(a = w ∧ b = z)) (n : ℕ) (o : Fin n → J.ι w) (t : Fin n → J.ι z) : entry a b X w z n o t = fun _ => 0 := by
  funext l
  unfold entry
  rw [dite_eq_right h]

lemma entry_component : (entry a b X).component a b = X := by
  funext w z n o t l
  exact congrFun (entry_self (J := J) (a := a) (b := b) (X := X) n o t) l

lemma symDeriv_const_zero (L : ℝ) (N : ℕ) {n : ℕ} (l : Fin n → Pt) : symDeriv L N (fun _ : Fin n → Pt => (0 : ℂ)) l = 0 := symDeriv_eq_zero L N (Eventually.of_forall fun _ => rfl)

lemma entry_row {P : CalcParam} {L : ℝ} {N : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ n (o : Fin n → (Idx.single (J.ι a)).ι ()) l, Room P.m P.Y (1 / 6) l → ∀ s : Finset (Idx.single (J.ι b)).W, ∑ z ∈ s, ∑ t, symDeriv L N (X () z n o t) l ≤ B)
    (w : J.W) (n : ℕ) (o : Fin n → J.ι w) (l : Fin n → Pt) (hl : Room P.m P.Y (1 / 6) l) (s : Finset J.W) : ∑ z ∈ s, ∑ t, symDeriv L N (entry a b X w z n o t) l ≤ B := by
  classical
  by_cases hw : a = w
  · subst hw
    have h0 : ∀ z, z ≠ b → ∑ t, symDeriv L N (entry a b X a z n o t) l = 0 := fun z hz =>
      Finset.sum_eq_zero fun t _ => by rw [entry_ne fun h => hz h.2.symm]; exact symDeriv_const_zero L N l
    have h1 : ∑ t, symDeriv L N (entry a b X a b n o t) l ≤ B := by
      have h2 : ∑ t : Fin n → J.ι b, symDeriv L N (X () () n o t) l ≤ B :=
        (Finset.sum_singleton (fun z : (Idx.single (J.ι b)).W => ∑ t, symDeriv L N (X () z n o t) l) ()).ge.trans (h n o l hl {()})
      simp only [entry_self]
      exact h2
    by_cases hb : b ∈ s
    · rw [Finset.sum_eq_single_of_mem b hb fun z _ hz => h0 z hz]; exact h1
    · rw [Finset.sum_eq_zero fun z hz => h0 z fun h => hb (h ▸ hz)]; exact hB
  · rw [Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun t _ => by rw [entry_ne fun h => hw h.1]; exact symDeriv_const_zero L N l]
    exact hB

lemma entry_col {P : CalcParam} {L : ℝ} {N : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ n (t : Fin n → (Idx.single (J.ι b)).ι ()) l, Room P.m P.Y (1 / 6) l → ∀ s : Finset (Idx.single (J.ι a)).W, ∑ w ∈ s, ∑ o, symDeriv L N (X w () n o t) l ≤ B)
    (z : J.W) (n : ℕ) (t : Fin n → J.ι z) (l : Fin n → Pt) (hl : Room P.m P.Y (1 / 6) l) (s : Finset J.W) : ∑ w ∈ s, ∑ o, symDeriv L N (entry a b X w z n o t) l ≤ B := by
  classical
  by_cases hz : b = z
  · subst hz
    have h0 : ∀ w, w ≠ a → ∑ o, symDeriv L N (entry a b X w b n o t) l = 0 := fun w hw =>
      Finset.sum_eq_zero fun o _ => by rw [entry_ne fun h => hw h.1.symm]; exact symDeriv_const_zero L N l
    have h1 : ∑ o, symDeriv L N (entry a b X a b n o t) l ≤ B := by
      have h2 : ∑ o : Fin n → J.ι a, symDeriv L N (X () () n o t) l ≤ B :=
        (Finset.sum_singleton (fun w : (Idx.single (J.ι a)).W => ∑ o, symDeriv L N (X w () n o t) l) ()).ge.trans (h n t l hl {()})
      simp only [entry_self]
      exact h2
    by_cases ha : a ∈ s
    · rw [Finset.sum_eq_single_of_mem a ha fun w _ hw => h0 w hw]; exact h1
    · rw [Finset.sum_eq_zero fun w hw => h0 w fun h => ha (h ▸ hw)]; exact hB
  · rw [Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun o _ => by rw [entry_ne fun h => hz h.2]; exact symDeriv_const_zero L N l]
    exact hB

theorem entry_isSym {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} (hK : ∀ N, 0 ≤ K N) (h : IsSym P K L A X) : IsSym P K L A (entry a b X) where
  scale_pos := h.scale_pos
  amp := h.amp
  perm w z n π o t l := by
    by_cases hwz : a = w ∧ b = z
    · obtain ⟨rfl, rfl⟩ := hwz
      rw [entry_self, entry_self]; exact h.perm () () n π o t l
    · rw [entry_ne hwz, entry_ne hwz]
  smooth w z n o t := by
    by_cases hwz : a = w ∧ b = z
    · obtain ⟨rfl, rfl⟩ := hwz
      rw [entry_self]; exact h.smooth () () n o t
    · rw [entry_ne hwz]; exact contDiffOn_const
  row N w n o l hl s := entry_row (mul_nonneg (mul_nonneg (hK N) h.amp) (Real.rpow_nonneg h.scale_pos.le _)) (fun n o l hl s => h.row N () n o l hl s) w n o l hl s
  col N z n t l hl s := entry_col (mul_nonneg (mul_nonneg (hK N) h.amp) (Real.rpow_nonneg h.scale_pos.le _)) (fun n t l hl s => h.col N () n t l hl s) z n t l hl s
  merge w z n n' π o t l l' hπ hM hl hd := by
    by_cases hwz : a = w ∧ b = z
    · obtain ⟨rfl, rfl⟩ := hwz
      rw [entry_self, entry_self]; exact h.merge () () n n' π o t l l' hπ hM hl hd
    · rw [entry_ne hwz, entry_ne hwz]
  occupied w z n o t l h0 := by
    by_cases hwz : a = w ∧ b = z
    · obtain ⟨rfl, rfl⟩ := hwz
      rw [entry_self] at h0; exact h.occupied () () n o t l h0
    · rw [entry_ne hwz] at h0; exact absurd rfl h0
  sep w z n o t l hl h0 := by
    by_cases hwz : a = w ∧ b = z
    · obtain ⟨rfl, rfl⟩ := hwz
      rw [entry_self] at h0; exact h.sep () () n o t l hl h0
    · rw [entry_ne hwz] at h0; exact absurd rfl h0

theorem entry_flat {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} (hK : ∀ N, 0 ≤ K N) (hA : 0 ≤ A) (h : Flat P K L A X) : Flat P K L A (entry a b X) :=
  ⟨fun N w n o l hl s => entry_row (mul_nonneg (hK N) hA) (fun n o l hl s => h.1 N () n o l hl s) w n o l hl s,
    fun N z n t l hl s => entry_col (mul_nonneg (hK N) hA) (fun n t l hl s => h.2 N () n t l hl s) z n t l hl s⟩

open Classical in
/-- A function on the component `a`, zero on the other ones. -/
noncomputable def onComp (a : J.W) (ξ : ∀ n : ℕ, (Fin n → J.ι a) → (Fin n → Pt) → ℂ) : ∀ (w : J.W) (n : ℕ), (Fin n → J.ι w) → (Fin n → Pt) → ℂ :=
  fun w n o l => if h : a = w then ξ n (fun c => h.symm ▸ o c) l else 0

lemma diag_onComp (ξ : ∀ n : ℕ, (Fin n → J.ι a) → (Fin n → Pt) → ℂ) : Sym.diag (onComp a ξ) = entry a a (Sym.diag (I := Idx.single (J.ι a)) fun _ => ξ) := by
  classical
  funext w z n o t l
  by_cases hwz : a = w ∧ a = z
  · obtain ⟨rfl, rfl⟩ := hwz
    rw [entry_self]
    by_cases ho : o = t ∧ Function.Surjective o
    · obtain ⟨rfl, ho⟩ := ho
      have h1 : Sym.diag (I := Idx.single (J.ι a)) (fun _ => ξ) () () n o o l = ξ n o l := diag_self (I := Idx.single (J.ι a)) (fun _ => ξ) () o ho l
      rw [diag_self _ _ _ ho, h1]
      unfold onComp
      rw [dite_eq_left rfl]
    · have h1 : Sym.diag (onComp a ξ) a a n o t l = 0 := by
        by_contra h0
        obtain ⟨h2, h3⟩ := diag_ne h0
        exact ho ⟨eq_of_heq (Sigma.mk.inj h2).2, h3⟩
      have h2 : Sym.diag (I := Idx.single (J.ι a)) (fun _ => ξ) () () n o t l = 0 := by
        by_contra h0
        obtain ⟨h2, h3⟩ := diag_ne (I := Idx.single (J.ι a)) h0
        exact ho ⟨eq_of_heq (Sigma.mk.inj h2).2, h3⟩
      rw [h1, h2]
  · rw [entry_ne hwz]
    unfold Sym.diag onComp
    by_cases h1 : w = z
    · subst h1
      rw [dite_eq_left rfl, dite_eq_right fun h => hwz ⟨h, h⟩, ite_self]
    · rw [dite_eq_right h1]

end entry

/-! ### Families with one occupied component -/

section fam
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {J : Idx}

lemma famSingle_ne {w z : J.W} (h : z ≠ w) (x : T.HH (J.ι w)) : (T.famSingle J w x : T.Fam J) z = 0 := by
  unfold ScalingLimit.famSingle
  classical exact Pi.single_eq_of_ne h _

lemma famSingle_unit {ι : Type} [Fintype ι] [DecidableEq ι] (u : T.Fam (Idx.single ι)) : T.famSingle (Idx.single ι) () (u ()) = u := by
  ext w
  obtain rfl : w = () := rfl
  exact famSingle_self (I := Idx.single ι) () (u ())

lemma norm_single {ι : Type} [Fintype ι] [DecidableEq ι] (u : T.Fam (Idx.single ι)) : ‖u‖ = ‖u ()‖ := by
  conv_lhs => rw [← famSingle_unit u]
  exact LinearIsometry.norm_map _ _

/-- The small boost of one component. -/
noncomputable def stepOp (T : ScalingLimit S) {ι : Type} [Fintype ι] (j : Fin 2) (L τ : ℝ) (x : T.HH ι) : T.HH ι := T.evol L (HT.map (fun _ => T.boost j (τ / L)) (T.evol (-L) x))

lemma boostStep_apply (I : Idx) (j : Fin 2) (L τ : ℝ) (v : T.Fam I) (w : I.W) : (T.boostStep I j L τ v) w = stepOp T j L τ (v w) := by
  unfold ScalingLimit.boostStep stepOp
  change (T.evolF I L (famMap T (fun _ => HT.map fun _ => T.boost j (τ / L)) (T.evolF I (-L) v))) w = _
  rw [evolF_apply, famMap_apply _ 1 (fun w => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [HT.norm_map_of_isometry _ (fun _ y => T.boost_norm _ _ y), one_mul]), evolF_apply]

lemma stepOp_zero {ι : Type} [Fintype ι] (j : Fin 2) (L τ : ℝ) : stepOp T j L τ (0 : T.HH ι) = 0 := by
  unfold stepOp; rw [map_zero, map_zero, map_zero]

lemma norm_boostStep (I : Idx) (j : Fin 2) (L τ : ℝ) (v : T.Fam I) : ‖T.boostStep I j L τ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fam, norm_sq_fam]
  refine tsum_congr fun w => ?_
  rw [boostStep_apply, stepOp, norm_evol, HT.norm_map_of_isometry _ (fun _ y => T.boost_norm _ _ y), norm_evol]

lemma boostStep_single (j : Fin 2) (L τ : ℝ) (a : J.W) (x : T.HH (J.ι a)) : T.boostStep J j L τ (T.famSingle J a x) = T.famSingle J a (stepOp T j L τ x) := by
  ext w
  rw [boostStep_apply]
  by_cases h : w = a
  · subst h
    rw [famSingle_self, famSingle_self]
  · rw [famSingle_ne h, famSingle_ne h, stepOp_zero]

variable (Em : T.Embedding ω)

/-- A state of one component is a state of the family. -/
lemma isState_famSingle [Finite J.W] {c L Y' q : ℝ} {B : Reg J} {a : J.W} {u : T.Fam (Idx.single (J.ι a))} (h : IsState Em c L Y' q (I := Idx.single (J.ι a)) (fun _ => B a) u)
    {x : T.HH (J.ι a)} (hx : u () = x) : IsState Em c L Y' q B (T.famSingle J a x) where
  occupied w := by
    by_cases hw : w = a
    · subst hw
      rw [famSingle_self, ← hx]
      exact h.occupied ()
    · rw [famSingle_ne hw]; exact map_zero _
  energy := by
    obtain ⟨e, he, hd⟩ := h.energy
    obtain ⟨y, hy⟩ : ∃ y : T.HH (J.ι a), e () = y := ⟨_, rfl⟩
    refine ⟨T.famSingle J a y, fun w => ?_, ?_⟩
    · by_cases hw : w = a
      · subst hw
        rw [famSingle_self, ← hy]
        exact he ()
      · rw [famSingle_ne hw]; exact fun g _ _ => map_zero _
    · rw [← map_sub, LinearIsometry.norm_map, ← hx, ← hy]
      rw [norm_single] at hd
      exact hd
  norm := by
    rw [LinearIsometry.norm_map, ← hx]
    exact (norm_single u).symm.le.trans h.norm
  summable := Summable.of_finite
  tail := by
    have h1 : tailSq Em B (T.famSingle J a x) = tailSq Em (I := Idx.single (J.ι a)) (fun _ => B a) u := by
      have h2 : tailSq Em (I := Idx.single (J.ι a)) (fun _ => B a) u = ‖Em.emb (J.ι a) x - S.KE ω (B a) (Em.emb (J.ι a) x)‖ ^ 2 := by
        rw [← hx]
        change ∑' w : Unit, _ = _
        rw [tsum_fintype, Fintype.sum_unique]
        rfl
      rw [h2]
      unfold tailSq
      rw [tsum_eq_single a fun w hw => by rw [famSingle_ne hw]; simp, famSingle_self]
    rw [h1]; exact h.tail

/-- States for larger regions. -/
lemma isState_mono {I : Idx} {c L Y' q : ℝ} {B B' : Reg I} (hB : ∀ w, B w ⊆ B' w) {u : T.Fam I} (h : IsState Em c L Y' q B u) : IsState Em c L Y' q B' u where
  occupied := h.occupied
  energy := h.energy
  norm := h.norm
  summable := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun w => pow_le_pow_left₀ (norm_nonneg _) (LimB.norm_sub_KE_mono S (hB w) _) 2) h.summable
  tail := (Summable.tsum_le_tsum (fun w => pow_le_pow_left₀ (norm_nonneg _) (LimB.norm_sub_KE_mono S (hB w) _) 2)
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun w => pow_le_pow_left₀ (norm_nonneg _) (LimB.norm_sub_KE_mono S (hB w) _) 2) h.summable) h.summable).trans h.tail

end fam

/-- The family with the two components `ι` and `κ`. -/
def two (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] : Idx where
  W := Bool
  ι := fun w => Bool.rec ι κ w
  fin := fun w => Bool.rec (inferInstanceAs (Fintype ι)) (inferInstanceAs (Fintype κ)) w
  dec := fun w => Bool.rec (inferInstanceAs (DecidableEq ι)) (inferInstanceAs (DecidableEq κ)) w

section step
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} (𝒞 : Calculus Em P)

/-- Balls about the origin in every factor. -/
def ball0 (r : ℝ) (I : Idx) : Reg I := fun _ => {x | dist x.2 0 ≤ r}

lemma ball0_cell {r L : ℝ} (h : r ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))) (I : Idx) : IsCell L (ball0 r I) := fun _ => ⟨fun _ => 0, fun _ hx => le_trans hx h⟩

/-- For large scales every symbol is tame on balls. -/
lemma ball0_tame : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (r : ℝ) (I J : Idx) (Ψ : Sym I J), r ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) → Tame P 𝒞.r₀ L (ball0 r I) Ψ := by
  obtain ⟨L₀, h⟩ := Tame.of_ball P 𝒞.r₀ 𝒞.r₀_pos.le
  exact ⟨L₀, fun L hL r I J Ψ hr => h L hL I J _ Ψ fun _ _ hx => le_trans hx hr⟩

lemma zero_isSym {K : ℕ → ℝ} (hK : ∀ N, 0 ≤ K N) {L : ℝ} (hL : 0 < L) (I J : Idx) : IsSym P K L 1 (fun _ _ _ _ _ _ => 0 : Sym I J) where
  scale_pos := hL
  amp := zero_le_one
  perm _ _ _ _ _ _ _ := rfl
  smooth _ _ _ _ _ := contDiffOn_const
  row N w n o l _ s := by
    rw [Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun t _ => symDeriv_const_zero L N l]
    exact mul_nonneg (mul_nonneg (hK N) zero_le_one) (Real.rpow_nonneg hL.le _)
  col N z n t l _ s := by
    rw [Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun o _ => symDeriv_const_zero L N l]
    exact mul_nonneg (mul_nonneg (hK N) zero_le_one) (Real.rpow_nonneg hL.le _)
  merge _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  occupied _ _ _ _ _ _ h := absurd rfl h
  sep _ _ _ _ _ _ _ h := absurd rfl h

lemma op_zero {K : ℕ → ℝ} (hK : ∀ N, 0 ≤ K N) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (r : ℝ), r ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) → 𝒞.op L (ball0 r I) (fun _ _ _ _ _ _ => 0 : Sym I J) = 0 := by
  obtain ⟨L₁, h1⟩ := 𝒞.smul K
  obtain ⟨L₂, h2⟩ := ball0_tame 𝒞
  refine ⟨max 1 (max L₁ L₂), fun L hL I J r hr => ?_⟩
  have e1 : 1 ≤ L := (le_max_left _ _).trans hL
  have e2 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have e3 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have h3 := h1 L e2 (ball0 r I) 0 (fun _ _ _ _ _ _ => 0 : Sym I J) 1 (zero_isSym hK (by linarith) I J) (ball0_cell hr I) (h2 L e3 r I J _ hr)
  have h4 : (fun (_ : I.W) (_ : J.W) (n : ℕ) (_ : Fin n → I.ι _) (_ : Fin n → J.ι _) (_ : Fin n → Pt) => (0 : ℂ) * 0) = (fun _ _ _ _ _ _ => 0 : Sym I J) := by
    funext w z n o t l; exact mul_zero _
  rw [h4] at h3
  refine h3.trans (ContinuousLinearMap.ext fun v => ?_)
  exact zero_smul ℂ _

/-- **Commutators with small boosts** for symbols from the factors `ι` to the factors `κ`, on states in balls of radius `2 L^{1+δ}`. -/
theorem step_comm {K : ℕ → ℝ} (hK : ∀ N, 0 ≤ K N) : ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ L ≥ L₀, ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (F : Sym (Idx.single ι) (Idx.single κ))
    (ξ : ∀ n : ℕ, (Fin n → ι) → (Fin n → Pt) → ℂ) (u : T.Fam (Idx.single ι)) (Y' q τ : ℝ) (j : Fin 2), IsSym P K L 1 F → Flat P K L 1 F → IsSym P K L 1 (Sym.diag (I := Idx.single ι) fun _ => ξ) →
    Flat P K L 1 (Sym.diag (I := Idx.single ι) fun _ => ξ) → |τ| ≤ 1 → Y' ≤ P.Y → 0 ≤ q → IsState Em 1 L Y' q (ball0 (2 * L ^ (1 + P.δ)) _) u →
    (∀ n o t l, Room P.m P.Y (1 / 6) l → F () () n o t l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ K 0 * L) →
    (∀ n o t l, Room P.m P.Y (1 / 6) l → (∀ᶠ l' in nhds l, F () () n o t l' = F () () n o t l) ∨ ∀ᶠ l' in nhds l, ξ n o l' = 1) →
      ‖𝒞.op L (Reg.nbhd (L ^ (1 / 4 : ℝ)) (ball0 (2 * L ^ (1 + P.δ)) _)) F (T.boostStep (Idx.single ι) j L τ u) - T.boostStep (Idx.single κ) j L τ (𝒞.op L (ball0 (2 * L ^ (1 + P.δ)) _) F u)‖ ≤
        C / L * ‖𝒞.op L (ball0 (2 * L ^ (1 + P.δ)) _) (Sym.diag (I := Idx.single ι) fun _ => ξ) u‖ + C * q * L ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, L₁, h1⟩ := 𝒞.boost_comm K 1 one_pos
  obtain ⟨L₂, h2⟩ := 𝒞.component K
  obtain ⟨L₃, h3⟩ := Tame.of_ball P 𝒞.r₀ 𝒞.r₀_pos.le
  obtain ⟨L₄, h4⟩ := op_zero 𝒞 hK
  obtain ⟨L₅, h5⟩ := eventually_atTop.1 (eventually_cell P.δ 3)
  refine ⟨|C|, max 1 (max (max L₁ L₂) (max L₃ (max L₄ L₅))), abs_nonneg _, fun L hL ι κ _ _ _ _ F ξ u Y' q τ j hF hFf hξ hξf hτ hY hq hu hs hg => ?_⟩
  have e0 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL' := (le_max_right _ _).trans hL
  have e1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL')
  have e2 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL')
  have e3 : L₃ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL')
  have e4 : L₄ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL'))
  have e5 : L₅ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL'))
  have hL0 : 0 < L := by linarith
  have hδ := P.δ_pos
  set r := 2 * L ^ (1 + P.δ) with hr
  have hp1 : 1 ≤ L ^ (1 + P.δ) := Real.one_le_rpow e0 (by linarith)
  have hp2 : L ^ (1 / 4 : ℝ) ≤ L ^ (1 + P.δ) := Real.rpow_le_rpow_of_exponent_le e0 (by linarith)
  have hr3 : r + L ^ (1 / 4 : ℝ) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) := (by rw [hr]; linarith : _ ≤ 3 * L ^ (1 + P.δ)).trans (h5 L e5)
  have hr2 : r ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) := (le_add_of_nonneg_right (Real.rpow_nonneg hL0.le _)).trans hr3
  -- the family with two components
  let J := two ι κ
  have : Finite J.W := inferInstanceAs (Finite Bool)
  let a : J.W := false
  let b : J.W := true
  let Ψ : Sym J J := entry a b F
  let B : Reg J := ball0 r J
  have hnb : ∀ w, Reg.nbhd (L ^ (1 / 4 : ℝ)) B w ⊆ {x | dist x.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := fun w x hx => by
    obtain ⟨y, hy, hxy⟩ := hx
    have hy' : dist y 0 ≤ r := hy
    have := dist_triangle x.2 y 0
    exact le_trans (by linarith) hr3
  have hB : ∀ w, B w ⊆ {x | dist x.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := fun w x hx => le_trans hx hr2
  have hcellB : IsCell L B := ball0_cell hr2 J
  have hcellN : IsCell L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) := fun w => ⟨fun _ => 0, hnb w⟩
  have hΨ : IsSym P K L 1 Ψ := entry_isSym hK hF
  have hdiag : Sym.diag (onComp (J := J) a ξ) = entry a a (Sym.diag (I := Idx.single (J.ι a)) fun _ => ξ) := diag_onComp (J := J) (a := a) ξ
  have hΞ : IsSym P K L 1 (Sym.diag (onComp (J := J) a ξ)) := by rw [hdiag]; exact entry_isSym hK hξ
  have hΞf : Flat P K L 1 (Sym.diag (onComp (J := J) a ξ)) := by rw [hdiag]; exact entry_flat hK zero_le_one hξf
  let U : T.Fam J := T.famSingle J a (u ())
  have hU : IsState Em 1 L Y' q B U := isState_famSingle Em (J := J) (a := a) (u := u) hu rfl
  have key := h1 L e1 J Ψ (onComp (J := J) a ξ) B U Y' q τ j hΨ (entry_flat hK zero_le_one hFf) hΞ hΞf hτ (fun w => subset_rfl) hY hU (fun w z n o t l hl h0 => by
      by_cases hwz : a = w ∧ b = z
      · obtain ⟨rfl, rfl⟩ := hwz
        have h0' : F () () n o t l ≠ 0 := by rw [← congrFun (entry_self (J := J) (a := a) (b := b) (X := F) n o t) l]; exact h0
        exact hs n o t l hl h0'
      · exact absurd (congrFun (entry_ne (X := F) hwz n o t) l) h0) (fun w z n o t l hl => by
      by_cases hwz : a = w ∧ b = z
      · obtain ⟨rfl, rfl⟩ := hwz
        have h0 := entry_self (J := J) (a := a) (b := b) (X := F) n o t
        have h0' : onComp (J := J) a ξ a n o = ξ n o := by
          funext l'
          unfold onComp
          rw [dite_eq_left rfl]
        rcases hg n o t l hl with h | h
        · left
          change ∀ᶠ l' in nhds l, entry a b F a b n o t l' = entry a b F a b n o t l
          rw [h0]; exact h
        · right; rw [h0']; exact h
      · left
        have h0 := entry_ne (X := F) hwz n o t
        change ∀ᶠ l' in nhds l, entry a b F w z n o t l' = entry a b F w z n o t l
        rw [h0]; exact Eventually.of_forall fun _ => rfl)
  -- the value in the target component
  have hc : ∀ (B' : Reg J) (_ : IsCell L B') (_ : ∀ w, B' w ⊆ {x | dist x.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))}) (x : T.Fam (Idx.single ι)),
      (𝒞.op L B' Ψ (T.famSingle J a (x ())) : T.Fam J) b = (𝒞.op L (I := Idx.single ι) (J := Idx.single κ) (fun _ => B' a) F x : T.Fam (Idx.single κ)) () := fun B' hB' hb' x => by
    have h6 := h2 L e2 B' Ψ 1 a b (x ()) hΨ hB' (h3 L e3 J J B' Ψ hb')
    have h7 : Ψ.component a b = F := entry_component
    rw [h7] at h6
    refine h6.trans ?_
    exact congrArg (fun y : T.Fam (Idx.single ι) => (𝒞.op L (I := Idx.single ι) (J := Idx.single κ) (fun _ => B' a) F y : T.Fam (Idx.single κ)) ()) (famSingle_unit x)
  have hleft : ‖𝒞.op L (Reg.nbhd (L ^ (1 / 4 : ℝ)) (ball0 r _)) F (T.boostStep (Idx.single ι) j L τ u) - T.boostStep (Idx.single κ) j L τ (𝒞.op L (ball0 r _) F u)‖ ≤
      ‖𝒞.op L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) Ψ (T.boostStep J j L τ U) - T.boostStep J j L τ (𝒞.op L B Ψ U)‖ := by
    have h8 : T.boostStep J j L τ U = T.famSingle J a ((T.boostStep (Idx.single ι) j L τ u) ()) :=
      (boostStep_single j L τ a (u ())).trans (congrArg (T.famSingle J a) (boostStep_apply (Idx.single ι) j L τ u ()).symm)
    have k1 : (𝒞.op L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) Ψ (T.boostStep J j L τ U) : T.Fam J) b = (𝒞.op L (Reg.nbhd (L ^ (1 / 4 : ℝ)) (ball0 r _)) F (T.boostStep (Idx.single ι) j L τ u) : T.Fam (Idx.single κ)) () := by
      rw [h8]
      exact hc _ hcellN hnb (T.boostStep (Idx.single ι) j L τ u)
    have k2 : (T.boostStep J j L τ (𝒞.op L B Ψ U) : T.Fam J) b = (T.boostStep (Idx.single κ) j L τ (𝒞.op L (ball0 r _) F u) : T.Fam (Idx.single κ)) () :=
      (boostStep_apply J j L τ _ b).trans ((congrArg (stepOp T j L τ) (hc B hcellB hB u)).trans (boostStep_apply (Idx.single κ) j L τ _ ()).symm)
    refine le_trans (le_of_eq ?_) (lp.norm_apply_le_norm two_ne_zero (𝒞.op L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) Ψ (T.boostStep J j L τ U) - T.boostStep J j L τ (𝒞.op L B Ψ U)) b)
    refine (norm_single _).trans ?_
    exact congrArg norm (congrArg₂ (fun x y : T.HH κ => x - y) k1.symm k2.symm)
  have hright : ‖𝒞.op L B (Sym.diag (onComp (J := J) a ξ)) U‖ ≤ ‖𝒞.op L (ball0 r _) (Sym.diag (I := Idx.single ι) fun _ => ξ) u‖ := by
    set V := 𝒞.op L B (Sym.diag (onComp (J := J) a ξ)) U with hV
    have hVb : V b = 0 := by
      have h6 := h2 L e2 B (Sym.diag (onComp (J := J) a ξ)) 1 a b (u ()) hΞ hcellB (h3 L e3 J J B _ hB)
      have h7 : (Sym.diag (onComp (J := J) a ξ)).component a b = fun _ _ _ _ _ _ => 0 := by
        rw [hdiag]
        funext w z n o t l
        exact congrFun (entry_ne (J := J) (a := a) (b := a) (w := a) (z := b) (fun h => Bool.false_ne_true h.2) n o t) l
      rw [h7] at h6
      refine h6.trans ?_
      have h8 := h4 L e4 (Idx.single (J.ι a)) (Idx.single (J.ι b)) r hr2
      change (𝒞.op L (ball0 r (Idx.single (J.ι a))) _ _ : T.Fam (Idx.single (J.ι b))) () = 0
      rw [h8]; rfl
    have hVa : V a = (𝒞.op L (ball0 r _) (Sym.diag (I := Idx.single ι) fun _ => ξ) u : T.Fam (Idx.single ι)) () := by
      have h6 := h2 L e2 B (Sym.diag (onComp (J := J) a ξ)) 1 a a (u ()) hΞ hcellB (h3 L e3 J J B _ hB)
      have h7 : (Sym.diag (onComp (J := J) a ξ)).component a a = Sym.diag (I := Idx.single (J.ι a)) fun _ => ξ := by rw [hdiag, entry_component]
      rw [h7] at h6
      refine h6.trans ?_
      exact congrArg (fun y : T.Fam (Idx.single ι) => (𝒞.op L (ball0 r (Idx.single ι)) (Sym.diag (I := Idx.single ι) fun _ => ξ) y : T.Fam (Idx.single ι)) ()) (famSingle_unit u)
    have h9 : V = T.famSingle J a (V a) := by
      ext w
      by_cases hw : w = a
      · subst hw; rw [famSingle_self]
      · have hw' : w = b := by
          cases w
          · exact absurd rfl hw
          · rfl
        rw [famSingle_ne hw, hw', hVb]
    rw [h9, LinearIsometry.norm_map, hVa]
    exact (norm_single _).symm.le
  refine hleft.trans (key.trans ?_)
  have h10 : C / L ≤ |C| / L := div_le_div_of_nonneg_right (le_abs_self C) hL0.le
  have h11 : 0 ≤ L ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hL0.le _
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_right h10 (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hright (by positivity))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hq) h11

end step

end IsingCompleteness.VelMain.OutBoost
