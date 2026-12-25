-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitDB

/-!
# Functions of a configuration with uniform bounds, and their change in one unit of time

`RF m Y M s L A f`: the real function `f` of finitely many points has derivatives of order `N` at most `M N * A` at the scale `L`, and it is merge-invariant up to the distance `s L`. The change of such a function
in one unit of time has the amplitude `A / L`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Virial

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem db_fderiv {M : ℕ → ℝ} {f : E → F} {x : E} (h : DB M f x) : DB (fun N => M (N + 1)) (fderiv ℝ f) x :=
  ⟨h.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp), fun N => by rw [norm_iteratedFDeriv_fderiv]; exact h.2 (N + 1)⟩

theorem db_clm_apply {M M' : ℕ → ℝ} {f : E → F →L[ℝ] G} {g : E → F} {x : E} (hf : DB M f x) (hg : DB M' g x) : DB (mulB M M') (fun y => f y (g y)) x := by
  refine ⟨hf.1.clm_apply hg.1, fun N => ?_⟩
  obtain ⟨u, hu, hxu, hfu⟩ := exists_open_contDiffOn hf.1 N
  obtain ⟨v, hv, hxv, hgv⟩ := exists_open_contDiffOn hg.1 N
  have ho : IsOpen (u ∩ v) := hu.inter hv
  have hx : x ∈ u ∩ v := ⟨hxu, hxv⟩
  have h := norm_iteratedFDerivWithin_clm_apply (hfu.mono Set.inter_subset_left) (hgv.mono Set.inter_subset_right) ho.uniqueDiffOn hx (le_refl (N : WithTop ℕ∞))
  simp only [iteratedFDerivWithin_of_isOpen _ ho hx] at h
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 := hf.2 i
  have h2 := hg.2 (N - i)
  have h3 := hf.nonneg i
  gcongr

/-- A linear map of norm at most one after the function. -/
theorem db_clm_left {M : ℕ → ℝ} {f : E → F} {x : E} (Λ : F →L[ℝ] G) (hΛ : ‖Λ‖ ≤ 1) (h : DB M f x) : DB M (fun y => Λ (f y)) x :=
  ⟨Λ.contDiff.contDiffAt.comp x h.1, fun N => by
    refine (Λ.norm_iteratedFDeriv_comp_left h.1 (by exact_mod_cast le_top)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hΛ).trans (h.2 N)⟩

/-- A linear map of norm at most one before the function. -/
theorem db_clm_right {M : ℕ → ℝ} {f : F → G} {x : E} (Λ : E →L[ℝ] F) (hΛ : ‖Λ‖ ≤ 1) (h : DB M f (Λ x)) : DB M (fun y => f (Λ y)) x :=
  ⟨h.1.comp x Λ.contDiff.contDiffAt, fun N => by
    rw [iteratedFDeriv_comp_clm Λ h.1 N]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h.2 N))
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hΛ⟩

theorem db_unshift {M : ℕ → ℝ} {f : E → F} {z : E} (h : DB M (fun y => f (z + y)) 0) : DB M f z := by
  have h1 := DB.shift (f := fun y => f (z + y)) (a := -z) (x := z) (M := M) (by rwa [neg_add_cancel])
  simpa using h1

theorem db_const_smul {M : ℕ → ℝ} {f : E → F} {x : E} (a : ℝ) (h : DB M f x) : DB (fun N => |a| * M N) (fun y => a • f y) x :=
  ⟨contDiffAt_const.smul h.1, fun N => by
    have : iteratedFDeriv ℝ N (fun y => a • f y) x = a • iteratedFDeriv ℝ N f x := iteratedFDeriv_const_smul_apply (h.1.of_le (by exact_mod_cast le_top))
    rw [this, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.2 N) (abs_nonneg a)⟩

theorem db_const_mul {M : ℕ → ℝ} {f : E → ℝ} {x : E} (a : ℝ) (h : DB M f x) : DB (fun N => |a| * M N) (fun y => a * f y) x := db_const_smul a h

theorem db_sub {M M' : ℕ → ℝ} {f g : E → ℝ} {x : E} (hf : DB M f x) (hg : DB M' g x) : DB (fun N => M N + M' N) (fun y => f y - g y) x := by
  have h := hf.add (db_const_mul (-1) hg)
  simp only [abs_neg, abs_one, one_mul, neg_one_mul, ← sub_eq_add_neg] at h
  exact h

theorem norm_clm_fst_le : ‖ContinuousLinearMap.fst ℝ E F‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by rw [one_mul]; exact norm_fst_le z

theorem norm_clm_snd_le : ‖ContinuousLinearMap.snd ℝ E F‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by rw [one_mul]; exact norm_snd_le z

/-- Every function on a space with one point is constant. -/
theorem db_subsingleton [Subsingleton E] {f : E → F} {x : E} {C : ℝ} (h : ‖f x‖ ≤ C) (hC : 0 ≤ C) : DB (fun _ => C) f x := by
  have h1 : f = fun _ => f x := funext fun y => by rw [Subsingleton.elim y x]
  rw [h1]
  refine (DB.const (f x) x).mono fun N => ?_
  split_ifs
  · exact h
  · exact hC

end

/-! ### The motion of a configuration -/

/-- The configuration after the time `τ`. -/
noncomputable def fl (τ : ℝ) {n : ℕ} (l : Fin n → Pt) : Fin n → Pt := fun c => ((l c).1, (l c).2.1, (l c).2.2 + (τ / (l c).1) • (l c).2.1)

section
variable {m Y : ℝ} {n : ℕ}

theorem fl_zero (l : Fin n → Pt) : fl 0 l = l := by funext c; simp [fl]

theorem adm_fl {τ : ℝ} {l : Fin n → Pt} : Adm m Y (fl τ l) ↔ Adm m Y l := Iff.rfl

theorem movePts_zero (L : ℝ) (l : Fin n → Pt) : movePts L l 0 = l := by funext c; simp [movePts]

theorem movePts_add (L : ℝ) (l u u' : Fin n → Pt) : movePts L l (u + u') = movePts L (movePts L l u) u' := by
  funext c
  simp only [movePts, Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add, add_assoc]

theorem eventually_adm {L : ℝ} {l : Fin n → Pt} (hl : Adm m Y l) : ∀ᶠ u in nhds (0 : Fin n → Pt), Adm m Y (movePts L l u) := by
  have hc : Continuous fun u : Fin n → Pt => movePts L l u := by unfold movePts; fun_prop
  have h := hc.tendsto 0
  rw [movePts_zero] at h
  exact h.eventually (isOpen_adm.mem_nhds hl)

/-- The positions multiplied by `s`. -/
noncomputable def scaleX (n : ℕ) (s : ℝ) : (Fin n → Pt) →L[ℝ] (Fin n → Pt) :=
  ContinuousLinearMap.pi fun c => ((ContinuousLinearMap.fst ℝ ℝ (Graf.V2 × Graf.V2)).prod (((ContinuousLinearMap.fst ℝ Graf.V2 Graf.V2).comp (ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2))).prod
    (s • (ContinuousLinearMap.snd ℝ Graf.V2 Graf.V2).comp (ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2))))).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt) c)

theorem scaleX_apply (s : ℝ) (u : Fin n → Pt) (c : Fin n) : scaleX n s u c = ((u c).1, (u c).2.1, s • (u c).2.2) := rfl

theorem norm_scaleX_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ‖scaleX n s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_
  rw [scaleX_apply]
  have h := norm_le_pi_norm u c
  refine max_le ((norm_pt_le (u c)).1.trans h) (max_le ((norm_pt_le (u c)).2.1.trans h) ?_)
  change ‖s • (u c).2.2‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg h0]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans ((norm_pt_le _).2.2.trans h)

/-- A bound at the scale `r` is a bound at every smaller scale. -/
theorem db_rescale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : ℕ → ℝ} {f : (Fin n → Pt) → F} {L r : ℝ} {l : Fin n → Pt} (hL : 0 < L) (hr : L ≤ r) (h : DB M (fun u => f (movePts r l u)) 0) :
    DB M (fun u => f (movePts L l u)) 0 := by
  have hr0 : 0 < r := hL.trans_le hr
  have h1 := db_clm_right (f := fun u => f (movePts r l u)) (x := 0) (scaleX n (L / r)) (norm_scaleX_le (by positivity) ((div_le_one hr0).2 hr)) (by rwa [map_zero])
  refine h1.congr (Eventually.of_forall fun u => ?_)
  have h2 : movePts L l u = movePts r l (scaleX n (L / r) u) := by
    funext c
    simp only [movePts, scaleX_apply, smul_smul, mul_div_cancel₀ _ hr0.ne']
  simp only [h2]

/-- A vector of the plane as the position of the point `c`. -/
noncomputable def putX (c : Fin n) : Graf.V2 →L[ℝ] (Fin n → Pt) :=
  ContinuousLinearMap.pi fun d => if d = c then (ContinuousLinearMap.inr ℝ ℝ (Graf.V2 × Graf.V2)).comp (ContinuousLinearMap.inr ℝ Graf.V2 Graf.V2) else 0

theorem putX_apply (c d : Fin n) (x : Graf.V2) : putX c x d = if d = c then (0, 0, x) else 0 := by
  change (if d = c then (ContinuousLinearMap.inr ℝ ℝ (Graf.V2 × Graf.V2)).comp (ContinuousLinearMap.inr ℝ Graf.V2 Graf.V2) else 0) x = _
  split_ifs <;> rfl

theorem norm_putX_le (c : Fin n) : ‖putX c‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun d => ?_
  rw [putX_apply]
  split_ifs
  · simp [Prod.norm_def]
  · simp

/-- The velocities of the points, as a function of the shift. -/
noncomputable def velU (l : Fin n → Pt) (u : Fin n → Pt) : Fin n → Pt := fun c => (0, 0, ((l c).1 + (u c).1)⁻¹ • ((l c).2.1 + (u c).2.1))

theorem exists_vel1_DB (hm : 0 < m) (hY : m ≤ Y) : ∃ M : ℕ → ℝ, ∀ (n : ℕ) (l : Fin n → Pt) (c : Fin n), Adm m Y l → DB M (fun u : Fin n → Pt => ((l c).1 + (u c).1)⁻¹ • ((l c).2.1 + (u c).2.1)) 0 := by
  obtain ⟨I, hI⟩ := exists_invE_DB (m := m) (Y := Y) hm hY
  refine ⟨mulB I fun N => if N = 0 then 4 * Y else 1, fun n l c hl => ?_⟩
  have h1 := (hI (Fin n) n id Function.injective_id {c} 1 l ⟨c, by simp⟩ hl).1.smul (DB_momentum hm hl 1 c)
  refine h1.congr (Eventually.of_forall fun u => ?_)
  simp [movePts]

theorem exists_velU_DB (hm : 0 < m) (hY : m ≤ Y) : ∃ M : ℕ → ℝ, ∀ (n : ℕ) (l : Fin n → Pt), Adm m Y l → DB M (velU l) 0 := by
  obtain ⟨V, hV⟩ := exists_vel1_DB (m := m) (Y := Y) hm hY
  refine ⟨fun N => (⌊4 * Y / m⌋₊ : ℕ) * |V N|, fun n l hl => ?_⟩
  have h1 := DB.sum_le (f := fun (c : Fin n) (u : Fin n → Pt) => putX c (((l c).1 + (u c).1)⁻¹ • ((l c).2.1 + (u c).2.1))) (x := (0 : Fin n → Pt)) (Finset.univ : Finset (Fin n)) (fun c _ => db_clm_left (putX c) (norm_putX_le c) (hV n l c hl))
    (k := ⌊4 * Y / m⌋₊) (by simpa using adm_n_le hl hm)
  refine h1.congr (Eventually.of_forall fun u => ?_)
  funext d
  change velU l u d = (∑ i, (putX i) (((l i).1 + (u i).1)⁻¹ • ((l i).2.1 + (u i).2.1))) d
  rw [Finset.sum_apply]
  simp only [putX_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true, velU]

theorem movePts_velU {L τ : ℝ} (hL : 0 < L) (l u : Fin n → Pt) : movePts L l (u + (τ / L) • velU l u) = fl τ (movePts L l u) := by
  funext c
  have h1 : L * (τ / L * ((l c).1 + (u c).1)⁻¹) = τ / ((l c).1 + (u c).1) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hL.ne', div_eq_mul_inv]
  simp only [movePts, velU, fl, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, smul_add, smul_smul, h1, add_assoc]

/-- **The change in one unit of time.** -/
theorem exists_flowdiff (hm : 0 < m) (hY : m ≤ Y) (M : ℕ → ℝ) : ∃ M' : ℕ → ℝ, (∀ N, 0 ≤ M' N) ∧ ∀ (n : ℕ) (f : (Fin n → Pt) → ℝ) (L τ : ℝ) (l : Fin n → Pt), 1 ≤ L → 0 ≤ τ → τ ≤ 1 →
    (∀ l, Adm m Y l → DB M (fun u => f (movePts L l u)) 0) → Adm m Y l → DB (fun N => M' N * (τ / L)) (fun u => f (fl τ (movePts L l u)) - f (movePts L l u)) 0 := by
  obtain ⟨V, hV⟩ := exists_velU_DB (m := m) (Y := Y) hm hY
  let I₀ : ℕ → ℝ := fun _ => 1
  let Q : ℕ → ℝ := fun N => I₀ N + mulB I₀ V N
  refine ⟨fun N => |compB M Q (N + 1)|, fun N => abs_nonneg _, fun n f L τ l hL h0 h1 hf hl => ?_⟩
  have hL0 : 0 < L := by linarith
  let Θ : (Fin n → Pt) × ℝ → (Fin n → Pt) := fun z => z.1 + z.2 • velU l z.1
  have hτ0 : 0 ≤ τ / L := by positivity
  have hτ1 : τ / L ≤ 1 := (div_le_one hL0).2 (h1.trans hL)
  have hH : ∀ s ∈ Set.uIcc 0 (τ / L), DB (fun N => |compB M Q N|) (fun z => f (movePts L l (Θ z))) (0, s) := fun s hs => by
    rw [Set.uIcc_of_le hτ0] at hs
    have hs1 : |s| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], hs.2.trans hτ1⟩
    have a1 : DB I₀ (fun z : (Fin n → Pt) × ℝ => z.1) (0, s) := by
      have := DB.affine (0 : Fin n → Pt) (ContinuousLinearMap.fst ℝ (Fin n → Pt) ℝ) (0, s) (A := 1) (by simp) norm_clm_fst_le
      simpa [I₀] using this
    have a2 : DB I₀ (fun z : (Fin n → Pt) × ℝ => z.2) (0, s) := by
      have := DB.affine (0 : ℝ) (ContinuousLinearMap.snd ℝ (Fin n → Pt) ℝ) (0, s) (A := 1) (by simpa using hs1) norm_clm_snd_le
      simpa [I₀] using this
    have a3 : DB V (fun z : (Fin n → Pt) × ℝ => velU l z.1) (0, s) :=
      db_clm_right (f := velU l) (x := ((0 : Fin n → Pt), s)) (ContinuousLinearMap.fst ℝ (Fin n → Pt) ℝ) norm_clm_fst_le (hV n l hl)
    have a4 : DB Q Θ (0, s) := a1.add (a2.smul a3)
    have a5 : DB M (fun u => f (movePts L l u)) (Θ (0, s)) := by
      refine db_unshift ?_
      have h2 : Adm m Y (movePts L l (Θ (0, s))) := by
        have h3 : Θ (0, s) = 0 + (L * s / L) • velU l 0 := by simp only [Θ]; rw [mul_div_cancel_left₀ _ hL0.ne']
        rw [h3, movePts_velU hL0, movePts_zero, adm_fl]
        exact hl
      simpa only [movePts_add] using hf _ h2
    exact (DB.comp (g := fun u => f (movePts L l u)) a5 a4).abs
  have h2 := DB.param_sub (H := fun z => f (movePts L l (Θ z))) hH
  rw [abs_of_nonneg hτ0] at h2
  refine h2.congr (Eventually.of_forall fun u => ?_)
  simp only [Θ, movePts_velU hL0, zero_smul, add_zero]

end

/-! ### Functions of configurations -/

/-- Real functions of the configurations with uniform bounds. -/
structure RF (m Y : ℝ) (M : ℕ → ℝ) (s L A : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ) : Prop where
  nn : ∀ N, 0 ≤ M N
  amp : 0 ≤ A
  perm : ∀ n (π : Equiv.Perm (Fin n)) l, f n (l ∘ π) = f n l
  db : ∀ n l, Adm m Y l → DB (fun N => M N * A) (fun u => f n (movePts L l u)) 0
  merge : ∀ n n' (π : Fin n → Fin n') l l', Function.Surjective π → MergedPts π l l' → Adm m Y l → (∀ i j, π i = π j → ‖(l i).2.2 - (l j).2.2‖ ≤ s * L) → f n l = f n' l'

section
variable {m Y : ℝ} {M M' : ℕ → ℝ} {s s' L L' A A' : ℝ} {f g : ∀ n, (Fin n → Pt) → ℝ}

theorem RF.mono (h : RF m Y M s L A f) (hM : ∀ N, M N ≤ M' N) (hs : s' ≤ s) (hL : 0 ≤ L) (hA : A ≤ A') : RF m Y M' s' L A' f :=
  ⟨fun N => (h.nn N).trans (hM N), h.amp.trans hA, h.perm, fun n l hl => (h.db n l hl).mono fun N => mul_le_mul (hM N) hA h.amp ((h.nn N).trans (hM N)),
    fun n n' π l l' hπ hM hl hd => h.merge n n' π l l' hπ hM hl fun i j hij => (hd i j hij).trans (by gcongr)⟩

theorem RF.val (h : RF m Y M s L A f) {n : ℕ} {l : Fin n → Pt} (hl : Adm m Y l) : |f n l| ≤ M 0 * A := by
  have := (h.db n l hl).val
  rwa [movePts_zero, Real.norm_eq_abs] at this

theorem RF.add (h : RF m Y M s L A f) (h' : RF m Y M s L A' g) : RF m Y M s L (A + A') (fun n l => f n l + g n l) :=
  ⟨h.nn, add_nonneg h.amp h'.amp, fun n π l => by rw [h.perm, h'.perm], fun n l hl => ((h.db n l hl).add (h'.db n l hl)).mono fun N => by rw [mul_add],
    fun n n' π l l' hπ hM hl hd => by rw [h.merge n n' π l l' hπ hM hl hd, h'.merge n n' π l l' hπ hM hl hd]⟩

theorem RF.smul (h : RF m Y M s L A f) (a : ℝ) : RF m Y M s L (|a| * A) (fun n l => a * f n l) :=
  ⟨h.nn, mul_nonneg (abs_nonneg a) h.amp, fun n π l => by rw [h.perm], fun n l hl => (db_const_mul a (h.db n l hl)).mono fun N => le_of_eq (by ring),
    fun n n' π l l' hπ hM hl hd => by rw [h.merge n n' π l l' hπ hM hl hd]⟩

theorem RF.const (hM : ∀ N, 0 ≤ M N) (h0 : 1 ≤ M 0) (a : ℝ) : RF m Y M s L |a| (fun _ _ => a) :=
  ⟨hM, abs_nonneg a, fun _ _ _ => rfl, fun n l _ => (DB.const a _).mono fun N => by
      split_ifs with h
      · subst h; exact le_mul_of_one_le_left (abs_nonneg a) h0
      · exact mul_nonneg (hM N) (abs_nonneg a),
    fun _ _ _ _ _ _ _ _ _ => rfl⟩

/-- A bound at the scale `L'` is a bound at every smaller scale. -/
theorem RF.scale (h : RF m Y M s L' A f) (hs : 0 ≤ s) (hL : 0 < L) (hL' : L ≤ L') : RF m Y M s L A f :=
  ⟨h.nn, h.amp, h.perm, fun n l hl => db_rescale hL hL' (h.db n l hl), fun n n' π l l' hπ hM hl hd => h.merge n n' π l l' hπ hM hl fun i j hij => (hd i j hij).trans (by gcongr)⟩

theorem adm_of_merged {n n' : ℕ} (hm : 0 < m) {π : Fin n → Fin n'} {l : Fin n → Pt} {l' : Fin n' → Pt} (hπ : Function.Surjective π) (hM : MergedPts π l l') (hl : Adm m Y l) : Adm m Y l' := by
  constructor
  · intro j
    obtain ⟨c, hc⟩ := hπ j
    have hne : (Finset.univ.filter fun c => π c = j).Nonempty := ⟨c, by simp [hc]⟩
    constructor
    · rw [(hM j).1]
      exact (hl.1 c).1.trans_le (Finset.single_le_sum (f := fun c => (l c).1) (fun d _ => (hl.pos hm d).le) (by simp [hc]))
    · rw [(hM j).1, (hM j).2.1, Finset.mul_sum]
      exact (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum_of_nonempty hne fun d _ => (hl.1 d).2)
  · have : ∑ j, (l' j).1 = ∑ c, (l c).1 := by
      rw [← Finset.sum_fiberwise Finset.univ π]
      exact Finset.sum_congr rfl fun j _ => (hM j).1
    rw [this]
    exact hl.2

theorem merged_fl {n n' : ℕ} (hm : 0 < m) {π : Fin n → Fin n'} {l : Fin n → Pt} {l' : Fin n' → Pt} (hπ : Function.Surjective π) (hM : MergedPts π l l') (hl : Adm m Y l) (τ : ℝ) :
    MergedPts π (fl τ l) (fl τ l') := fun j => by
  refine ⟨(hM j).1, (hM j).2.1, ?_⟩
  have h1 : ∀ {n : ℕ} (l : Fin n → Pt) c, (l c).1 ≠ 0 → (fl τ l c).1 • (fl τ l c).2.2 = (l c).1 • (l c).2.2 + τ • (l c).2.1 := fun l c h => by
    simp only [fl, smul_add, smul_smul, mul_div_cancel₀ _ h]
  rw [h1 l' j ((adm_of_merged hm hπ hM hl).pos hm j).ne', Finset.sum_congr rfl fun c _ => h1 l c (hl.pos hm c).ne', Finset.sum_add_distrib, ← Finset.smul_sum, (hM j).2.2, (hM j).2.1]

theorem norm_vel_le {n : ℕ} (hm : 0 < m) {l : Fin n → Pt} (hl : Adm m Y l) (c : Fin n) : ‖((l c).1)⁻¹ • (l c).2.1‖ ≤ 2 := by
  have h := hl.pos hm c
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_iff₀ h, mul_comm]
  exact (hl.1 c).2.le

/-- In one unit of time distances change by at most four. -/
theorem dist_fl {n : ℕ} (hm : 0 < m) {l : Fin n → Pt} (hl : Adm m Y l) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (i j : Fin n) : ‖(fl τ l i).2.2 - (fl τ l j).2.2‖ ≤ ‖(l i).2.2 - (l j).2.2‖ + 4 := by
  have h2 : (fl τ l i).2.2 - (fl τ l j).2.2 = ((l i).2.2 - (l j).2.2) + τ • (((l i).1)⁻¹ • (l i).2.1 - ((l j).1)⁻¹ • (l j).2.1) := by
    simp only [fl, div_eq_mul_inv, mul_smul, smul_sub]; abel
  rw [h2]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_of_nonneg h0]
  have h3 := (norm_sub_le _ _).trans (add_le_add (norm_vel_le hm hl i) (norm_vel_le hm hl j))
  nlinarith [norm_nonneg (((l i).1)⁻¹ • (l i).2.1 - ((l j).1)⁻¹ • (l j).2.1)]

/-- **The change of a function in one unit of time** has the amplitude `A / L`. -/
theorem exists_RF_diff (hm : 0 < m) (hY : m ≤ Y) (M : ℕ → ℝ) : ∃ M' : ℕ → ℝ, ∀ (s s' L A : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), 1 ≤ L → s' * L + 4 ≤ s * L → RF m Y M s L A f →
    RF m Y M' s' L (A / L) (fun n l => f n (fl 1 l) - f n l) := by
  obtain ⟨M', h0, hM'⟩ := exists_flowdiff (m := m) (Y := Y) hm hY M
  refine ⟨M', fun s s' L A f hL hs h => ⟨h0, div_nonneg h.amp (by linarith), fun n π l => ?_, fun n l hl => ?_, fun n n' π l l' hπ hMe hl hd => ?_⟩⟩
  · have h1 : fl 1 (l ∘ π) = fl 1 l ∘ π := rfl
    rw [h1, h.perm, h.perm]
  · by_cases hA : A = 0
    · have h1 : ∀ l, Adm m Y l → f n l = 0 := fun l hl => by
        have := h.val hl
        rw [hA, mul_zero] at this
        exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
      refine ((DB.const (0 : ℝ) (0 : Fin n → Pt)).mono (M' := fun N => M' N * (A / L)) fun N => by simp [hA]).congr ?_
      filter_upwards [eventually_adm (L := L) hl] with u hu
      rw [h1 _ hu, h1 _ (adm_fl.2 hu), sub_zero]
    · have hA0 : 0 < A := lt_of_le_of_ne h.amp (Ne.symm hA)
      have h1 := hM' n (fun l => A⁻¹ * f n l) L 1 l hL zero_le_one le_rfl (fun l hl => (db_const_mul A⁻¹ (h.db n l hl)).mono fun N => by
        rw [abs_of_pos (inv_pos.2 hA0)]; exact le_of_eq (by field_simp)) hl
      refine ((db_const_mul A h1).mono fun N => ?_).congr (Eventually.of_forall fun u => ?_)
      · rw [abs_of_pos hA0]; exact le_of_eq (by ring)
      · field_simp
  · rw [h.merge n n' π l l' hπ hMe hl fun i j hij => (hd i j hij).trans (by linarith), h.merge n n' π _ _ hπ (merged_fl hm hπ hMe hl 1) (adm_fl.2 hl) fun i j hij => ?_]
    exact (dist_fl hm hl zero_le_one le_rfl i j).trans (by linarith [hd i j hij])

/-- The functions of this file are functions in the sense of the calculus. -/
theorem RF.isFun {P : CalcParam} (h : RF P.m P.Y M s L A f) (hL : 1 ≤ L) (n : ℕ) :
    (∀ (π : Equiv.Perm (Fin n)) l, (f n (l ∘ π) : ℂ) = f n l) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (fun l => (f n l : ℂ)) {l | Room P.m P.Y (1 / 6) l} ∧
      ∀ N l, Room P.m P.Y (1 / 6) l → symDeriv L N (fun l => (f n l : ℂ)) l ≤ M N * A * L ^ (P.δ * N) := by
  have hL0 : 0 < L := by linarith
  refine ⟨fun π l => by rw [h.perm], fun l hl => ?_, fun N l hl => ?_⟩
  · have h1 := (h.db n l (Room.adm P.m_pos P.Y_large hl)).1
    let u : (Fin n → Pt) → (Fin n → Pt) := fun l' c => ((l' c).1 - (l c).1, (l' c).2.1 - (l c).2.1, L⁻¹ • ((l' c).2.2 - (l c).2.2))
    have hu : ContDiffAt ℝ (⊤ : ℕ∞) u l := by unfold u; fun_prop
    have h2 : u l = 0 := by funext c; simp [u]
    have h3 := ContDiffAt.comp l (f := u) (by rw [h2]; exact h1) hu
    have h4 : (fun l => f n l) = (fun v => f n (movePts L l v)) ∘ u := by
      funext l'
      simp only [Function.comp]
      congr 1
      funext c
      simp only [movePts, u, smul_smul, mul_inv_cancel₀ hL0.ne', one_smul, add_sub_cancel]
    rw [← h4] at h3
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp l h3).contDiffWithinAt
  · have h1 := (h.db n l (Room.adm P.m_pos P.Y_large hl)).2 N
    have h2 : symDeriv L N (fun l => (f n l : ℂ)) l = ‖iteratedFDeriv ℝ N (fun u => f n (movePts L l u)) 0‖ :=
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := fun u => f n (movePts L l u)) (h.db n l (Room.adm P.m_pos P.Y_large hl)).1 (by exact_mod_cast le_top)
    rw [h2]
    exact h1.trans (le_mul_of_one_le_right (mul_nonneg (h.nn N) h.amp) (Real.one_le_rpow hL (mul_nonneg P.δ_pos.le (Nat.cast_nonneg N))))

end

end Virial

end IsingCompleteness
