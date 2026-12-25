-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitWeights

/-!
# Uniform bounds of the derivatives of the weights, the amplitudes, the centres and the kinetic energy
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {m Y : ℝ}

theorem adm_n_le {n : ℕ} {l : Fin n → Pt} (h : Adm m Y l) (hm : 0 < m) : n ≤ ⌊4 * Y / m⌋₊ := by simpa using h.card_le hm

theorem card_part_le (ι : Type) [Fintype ι] [DecidableEq ι] {k : ℕ} (h : Fintype.card ι ≤ k) : (Finset.univ : Finset (Graf.Part ι)).card ≤ 2 ^ 2 ^ k := by
  have h1 : Fintype.card (Graf.Part ι) ≤ Fintype.card (Finset (Finset ι)) :=
    Fintype.card_le_of_injective (fun a => a.parts) fun a b hab => Finpartition.ext hab
  rw [Finset.card_univ]
  refine h1.trans ?_
  rw [Fintype.card_finset, Fintype.card_finset]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

/-- The energies and the scaled positions of the points `ρ c`, as a linear map. -/
noncomputable def ptsMap {ι : Type} [Fintype ι] {n : ℕ} (ρ : ι → Fin n) (s : ℝ) : (Fin n → Pt) →L[ℝ] (ι → ℝ) × (ι → Graf.V2) :=
  (ContinuousLinearMap.pi fun c => (ContinuousLinearMap.fst ℝ ℝ (Graf.V2 × Graf.V2)).comp (ContinuousLinearMap.proj (ρ c))).prod
    (ContinuousLinearMap.pi fun c => s • ((ContinuousLinearMap.snd ℝ Graf.V2 Graf.V2).comp ((ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2)).comp (ContinuousLinearMap.proj (ρ c)))))

theorem norm_pt_le (p : Pt) : ‖p.1‖ ≤ ‖p‖ ∧ ‖p.2.1‖ ≤ ‖p‖ ∧ ‖p.2.2‖ ≤ ‖p‖ :=
  ⟨norm_fst_le p, (norm_fst_le p.2).trans (norm_snd_le p), (norm_snd_le p.2).trans (norm_snd_le p)⟩

theorem norm_ptsMap_le {ι : Type} [Fintype ι] {n : ℕ} (ρ : ι → Fin n) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ‖ptsMap ρ s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  have h : ∀ c, ‖u (ρ c)‖ ≤ ‖u‖ := fun c => norm_le_pi_norm u (ρ c)
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_)
  · exact (norm_pt_le _).1.trans (h c)
  · change ‖s • (u (ρ c)).2.2‖ ≤ ‖u‖
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans ((norm_pt_le _).2.2.trans (h c))

/-- The weights have uniform bounds. -/
theorem exists_wt_DB (Z : Cut) (hm : 0 < m) (hY : m ≤ Y) : ∃ M : ℕ → ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (ρ : ι → Fin n), Function.Injective ρ →
    ∀ (a : Graf.Part ι) (L₁ r : ℝ) (l : Fin n → Pt), 0 < L₁ → L₁ ≤ r → Adm m Y l → DB M (fun u => Z.wt r (fun c => movePts L₁ l u (ρ c)) a) 0 := by
  choose C hC using fun N => Graf.weight_symbol Z.θ (m / 2) (2 * Y) Z.σ (by linarith) (by linarith) Z.σ_pos N
  refine ⟨compB C fun N => if N = 0 then 2 * Y else 1, fun ι _ _ n ρ hρ a L₁ r l hL₁ hr hl => ?_⟩
  have hr0 : 0 < r := hL₁.trans_le hr
  have hl' := hl.comp hm hρ
  let G : (ι → ℝ) × (ι → Graf.V2) → ℝ := fun z => Graf.weight Z.θ r Z.σ z.1 (fun c => z.1 c • ((l (ρ c)).2.2 + r • z.2 c)) a
  let e : (ι → ℝ) × (ι → Graf.V2) := (fun c => (l (ρ c)).1, 0)
  have hG : DB C G e := by
    refine ⟨?_, fun N => hC N ι r _ (fun c => (l (ρ c)).2.2) a hr0 ⟨fun c => (hl'.1 c).1.le, hl'.2.le⟩⟩
    have h1 := (Graf.weight_smooth Z.θ r Z.σ hr0 Z.σ_pos a).contDiffAt (x := (e.1, fun c => e.1 c • ((l (ρ c)).2.2 + r • e.2 c))) (isOpen_posE.mem_nhds fun c => hl'.pos hm c)
    exact h1.comp (f := fun z : (ι → ℝ) × (ι → Graf.V2) => (z.1, fun c => z.1 c • ((l (ρ c)).2.2 + r • z.2 c))) e (by fun_prop)
  have hs0 : 0 ≤ L₁ / r := by positivity
  have hs1 : L₁ / r ≤ 1 := (div_le_one hr0).2 hr
  have hΛ : DB (fun N => if N = 0 then 2 * Y else 1) (fun u => e + ptsMap ρ (L₁ / r) u) 0 := by
    refine DB.affine e _ 0 ?_ (norm_ptsMap_le ρ hs0 hs1)
    rw [map_zero, add_zero]
    refine max_le ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun c => ?_) (by simp only [e, norm_zero]; linarith)
    rw [Real.norm_of_nonneg (hl'.pos hm c).le]
    exact hl'.le hm c
  have h2 := DB.comp (g := G) (f := fun u => e + ptsMap ρ (L₁ / r) u) (x := 0) (by simpa using hG) hΛ
  refine h2.congr (Eventually.of_forall fun u => ?_)
  have h3 : ∀ c, r • (L₁ / r) • (u (ρ c)).2.2 = L₁ • (u (ρ c)).2.2 := fun c => by rw [smul_smul, mul_div_cancel₀ _ hr0.ne']
  simp only [Cut.wt, G, e, ptsMap, movePts, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_pi', ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', _root_.smul_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply, zero_add, h3]
  rfl

/-- The amplitudes have uniform bounds. -/
theorem exists_amp_DB (Z : Cut) (hm : 0 < m) (hY : m ≤ Y) : ∃ M : ℕ → ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (ρ : ι → Fin n), Function.Injective ρ →
    ∀ (a : Graf.Part ι) (L₁ r : ℝ) (l : Fin n → Pt), 0 < L₁ → L₁ ≤ r → Adm m Y l → DB M (fun u => Z.amp r (fun c => movePts L₁ l u (ρ c)) a) 0 := by
  obtain ⟨M, hM⟩ := exists_wt_DB Z hm hY
  let B : ℕ := 2 ^ 2 ^ ⌊4 * Y / m⌋₊
  have hB : (0 : ℝ) < B := by positivity
  let S : ℕ → ℝ := fun N => B * |mulB M M N|
  obtain ⟨Q, hQ⟩ := exists_DB_of_compact (f := fun t : ℝ => (Real.sqrt t)⁻¹) (U := Set.Ioi 0) (K := Set.Icc (B : ℝ)⁻¹ (S 0)) isOpen_Ioi
    (fun t ht => ((Real.contDiffAt_sqrt (ne_of_gt ht)).inv (Real.sqrt_ne_zero'.2 ht)).contDiffWithinAt) isCompact_Icc fun t ht => lt_of_lt_of_le (inv_pos.2 hB) ht.1
  refine ⟨mulB M (compB Q S), fun ι _ _ n ρ hρ a L₁ r l hL₁ hr hl => ?_⟩
  have h1 := fun b => hM ι n ρ hρ b L₁ r l hL₁ hr hl
  have hr0 : 0 < r := hL₁.trans_le hr
  have hc : (Finset.univ : Finset (Graf.Part ι)).card ≤ B := card_part_le ι ((hl.comp hm hρ).card_le hm)
  have h2 : DB S (fun u => ∑ b, Z.wt r (fun c => movePts L₁ l u (ρ c)) b ^ 2) 0 := by
    have := DB.sum_le (f := fun b u => Z.wt r (fun c => movePts L₁ l u (ρ c)) b * Z.wt r (fun c => movePts L₁ l u (ρ c)) b) (x := 0) Finset.univ (fun b _ => (h1 b).mul (h1 b)) hc
    simpa only [sq] using this
  set w : ℝ := ∑ b, Z.wt r (fun c => movePts L₁ l 0 (ρ c)) b ^ 2 with hw
  have h3 : (B : ℝ)⁻¹ ≤ w := by
    have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => Z.wt r (fun c => movePts L₁ l 0 (ρ c)) b)
    rw [wt_sum Z hr0, one_pow, ← hw] at h4
    have h5 : ((Finset.univ : Finset (Graf.Part ι)).card : ℝ) ≤ B := by exact_mod_cast hc
    have h6 : 0 ≤ w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [inv_le_iff_one_le_mul₀ hB]
    nlinarith
  have h7 : w ≤ S 0 := (le_abs_self _).trans h2.val
  have h8 := (h1 a).mul (DB.comp (g := fun t : ℝ => (Real.sqrt t)⁻¹) (hQ w ⟨h3, h7⟩) h2)
  exact h8.congr (Eventually.of_forall fun u => div_eq_mul_inv _ _)

/-- The energy, the momentum and the scaled position of one point, as linear maps. -/
theorem DB_energy {n : ℕ} (hm : 0 < m) {l : Fin n → Pt} (hl : Adm m Y l) (L₁ : ℝ) (c : Fin n) : DB (fun N => if N = 0 then 2 * Y else 1) (fun u => (movePts L₁ l u c).1) 0 := by
  refine DB.affine (l c).1 ((ContinuousLinearMap.fst ℝ ℝ (Graf.V2 × Graf.V2)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt) c)) 0 ?_ ?_
  · rw [map_zero, add_zero, Real.norm_of_nonneg (hl.pos hm c).le]; exact hl.le hm c
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by rw [one_mul]; exact (norm_pt_le _).1.trans (norm_le_pi_norm u c)

theorem DB_momentum {n : ℕ} (hm : 0 < m) {l : Fin n → Pt} (hl : Adm m Y l) (L₁ : ℝ) (c : Fin n) : DB (fun N => if N = 0 then 4 * Y else 1) (fun u => (movePts L₁ l u c).2.1) 0 := by
  refine DB.affine (l c).2.1 ((ContinuousLinearMap.fst ℝ Graf.V2 Graf.V2).comp ((ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt) c))) 0 ?_ ?_
  · rw [map_zero, add_zero]; linarith [(hl.1 c).2, hl.le hm c]
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by rw [one_mul]; exact (norm_pt_le _).2.1.trans (norm_le_pi_norm u c)

/-- The inverse of the energy of a cluster. -/
theorem exists_invE_DB (hm : 0 < m) (_hY : m ≤ Y) : ∃ M : ℕ → ℝ, ∀ (ι : Type) [Fintype ι] (n : ℕ) (ρ : ι → Fin n), Function.Injective ρ → ∀ (D : Finset ι) (L₁ : ℝ) (l : Fin n → Pt), D.Nonempty → Adm m Y l →
    DB M (fun u => (∑ c ∈ D, (movePts L₁ l u (ρ c)).1)⁻¹) 0 ∧ DB M (fun u => ∑ c ∈ D, (movePts L₁ l u (ρ c)).1) 0 := by
  let S : ℕ → ℝ := fun N => (⌊4 * Y / m⌋₊ : ℕ) * |if N = 0 then 2 * Y else 1|
  obtain ⟨Q, hQ⟩ := exists_DB_of_compact (f := fun t : ℝ => t⁻¹) (U := Set.Ioi 0) (K := Set.Icc (m / 2) (S 0)) isOpen_Ioi
    (fun t ht => (contDiffAt_inv ℝ (ne_of_gt ht)).contDiffWithinAt) isCompact_Icc fun t ht => lt_of_lt_of_le (by linarith) ht.1
  refine ⟨fun N => |compB Q S N| + |S N|, fun ι _ n ρ hρ D L₁ l hD hl => ?_⟩
  have hc : D.card ≤ ⌊4 * Y / m⌋₊ := (Finset.card_le_univ D).trans ((hl.comp hm hρ).card_le hm)
  have h1 : DB S (fun u => ∑ c ∈ D, (movePts L₁ l u (ρ c)).1) 0 := DB.sum_le D (fun c _ => DB_energy hm hl L₁ (ρ c)) hc
  have h2 : m / 2 ≤ ∑ c ∈ D, (movePts L₁ l 0 (ρ c)).1 := by
    obtain ⟨c, hc⟩ := hD
    have h3 := Finset.single_le_sum (f := fun c => (movePts L₁ l 0 (ρ c)).1) (fun c _ => by simpa [movePts] using (hl.pos hm (ρ c)).le) hc
    refine le_trans ?_ h3
    simpa [movePts] using (hl.1 (ρ c)).1.le
  have h4 := DB.comp (g := fun t : ℝ => t⁻¹) (f := fun u => ∑ c ∈ D, (movePts L₁ l u (ρ c)).1) (x := 0) (hQ _ ⟨h2, (le_abs_self _).trans h1.val⟩) h1
  exact ⟨h4.mono fun N => (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)), h1.mono fun N => (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))⟩

/-- A smooth function with compact support has uniform bounds everywhere. -/
theorem exists_DB_of_support {f : Graf.V2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {R : ℝ} (hs : ∀ x, R ≤ ‖x‖ → f x = 0) : ∃ M : ℕ → ℝ, ∀ x, DB M f x := by
  obtain ⟨M, hM⟩ := exists_DB_of_compact (f := f) (U := Set.univ) (K := Metric.closedBall 0 R) isOpen_univ hf.contDiffOn (isCompact_closedBall 0 R) (Set.subset_univ _)
  refine ⟨fun N => |M N|, fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : Graf.V2) R
  · exact (hM x hx).abs
  · have h1 : R < ‖x‖ := by simpa using hx
    have h2 : f =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds h1)] with y hy using hs y hy.le
    exact ((DB.const (0 : ℝ) x).mono (M' := fun N => |M N|) fun N => by simp).congr h2

/-- The function of the centre of a cluster of bounded size. -/
theorem exists_centre_DB (Z : Cut) (hm : 0 < m) (hY : m ≤ Y) (C : ℝ) : ∃ M : ℕ → ℝ, ∀ (ι : Type) [Fintype ι] (n : ℕ) (ρ : ι → Fin n), Function.Injective ρ → Nonempty ι →
    ∀ (z : Graf.V2) (L₁ r : ℝ) (l : Fin n → Pt), 0 < L₁ → L₁ ≤ r → Adm m Y l → (∀ i j, ‖(l (ρ i)).2.2 - (l (ρ j)).2.2‖ ≤ C * r) →
      DB M (fun u => Z.ϖ (r⁻¹ • centre (fun c => movePts L₁ l u (ρ c)) - z)) 0 := by
  obtain ⟨V, hV⟩ := exists_DB_of_support Z.smooth Z.support
  obtain ⟨I, hI⟩ := exists_invE_DB (m := m) (Y := Y) hm hY
  let E : ℕ → ℝ := fun N => if N = 0 then 2 * Y else 1
  let X : ℕ → ℝ := fun N => if N = 0 then C else 1
  refine ⟨compB V (mulB I fun N => (⌊4 * Y / m⌋₊ : ℕ) * |mulB E X N|), fun ι _ n ρ hρ hne z L₁ r l hL₁ hr hl hd => ?_⟩
  obtain ⟨c₀⟩ := hne
  have hr0 : 0 < r := hL₁.trans_le hr
  let x₀ : Graf.V2 := r⁻¹ • (l (ρ c₀)).2.2
  have hs0 : 0 ≤ L₁ / r := by positivity
  have hs1 : L₁ / r ≤ 1 := (div_le_one hr0).2 hr
  have hX : ∀ c : ι, DB X (fun u : Fin n → Pt => (r⁻¹ • (l (ρ c)).2.2 - x₀) + (L₁ / r) • (u (ρ c)).2.2) 0 := fun c => by
    refine DB.affine _ ((L₁ / r) • ((ContinuousLinearMap.snd ℝ Graf.V2 Graf.V2).comp ((ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt) (ρ c))))) 0 ?_ ?_
    · rw [map_zero, add_zero, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0, mul_comm]
      exact hd c c₀
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
      change ‖(L₁ / r) • (u (ρ c)).2.2‖ ≤ 1 * ‖u‖
      rw [norm_smul, Real.norm_of_nonneg hs0, one_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans ((norm_pt_le _).2.2.trans (norm_le_pi_norm u (ρ c)))
  have hc : (Finset.univ : Finset ι).card ≤ ⌊4 * Y / m⌋₊ := (hl.comp hm hρ).card_le hm
  have h1 := (hI ι n ρ hρ Finset.univ L₁ l ⟨c₀, Finset.mem_univ _⟩ hl).1.smul (DB.sum_le Finset.univ (fun c _ => (DB_energy hm hl L₁ (ρ c)).smul (hX c)) hc)
  have h2 := DB.comp (g := fun y => Z.ϖ ((x₀ - z) + y)) ((hV _).shift) h1
  refine h2.congr ?_
  have h3 : ∀ᶠ u in nhds (0 : Fin n → Pt), 0 < ∑ c : ι, (movePts L₁ l u (ρ c)).1 := by
    have hcont : Continuous fun u : Fin n → Pt => ∑ c : ι, (movePts L₁ l u (ρ c)).1 := by unfold movePts; fun_prop
    refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
    exact Finset.sum_pos (fun c _ => by simpa [movePts] using hl.pos hm (ρ c)) ⟨c₀, Finset.mem_univ _⟩
  filter_upwards [h3] with u hu
  congr 1
  unfold centre
  set s : ℝ := ∑ c : ι, (movePts L₁ l u (ρ c)).1 with hs
  have h4 : ∀ c : ι, (movePts L₁ l u (ρ c)).1 • ((r⁻¹ • (l (ρ c)).2.2 - x₀) + (L₁ / r) • (u (ρ c)).2.2) = r⁻¹ • ((movePts L₁ l u (ρ c)).1 • (movePts L₁ l u (ρ c)).2.2) - (movePts L₁ l u (ρ c)).1 • x₀ := fun c => by
    have : (movePts L₁ l u (ρ c)).2.2 = (l (ρ c)).2.2 + L₁ • (u (ρ c)).2.2 := rfl
    rw [this, div_eq_inv_mul]
    module
  simp only [h4, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul, ← hs]
  rw [smul_sub, smul_smul s⁻¹ s, inv_mul_cancel₀ hu.ne', one_smul, smul_comm s⁻¹ r⁻¹]
  abel

/-- The velocity of a cluster. -/
theorem exists_velC_DB (hm : 0 < m) (hY : m ≤ Y) : ∃ M : ℕ → ℝ, ∀ (n : ℕ) (D : Finset (Fin n)) (L₁ : ℝ) (l : Fin n → Pt), Adm m Y l → DB M (fun u => velC (movePts L₁ l u) D) 0 := by
  obtain ⟨I, hI⟩ := exists_invE_DB (m := m) (Y := Y) hm hY
  let P : ℕ → ℝ := fun N => (⌊4 * Y / m⌋₊ : ℕ) * |if N = 0 then 4 * Y else 1|
  refine ⟨fun N => |mulB I P N|, fun n D L₁ l hl => ?_⟩
  rcases D.eq_empty_or_nonempty with rfl | hD
  · refine ((DB.const (0 : Graf.V2) (0 : Fin n → Pt)).mono (M' := fun N => |mulB I P N|) fun N => by simp).congr (Eventually.of_forall fun u => ?_)
    simp [velC]
  · have hc : D.card ≤ ⌊4 * Y / m⌋₊ := (Finset.card_le_univ D).trans (hl.card_le hm)
    exact ((hI (Fin n) n id Function.injective_id D L₁ l hD hl).1.smul (DB.sum_le D (fun c _ => DB_momentum hm hl L₁ c) hc)).abs

/-- The kinetic energy of the clusters relative to each other. -/
theorem exists_kin_DB (Z : Cut) (hm : 0 < m) (hY : m ≤ Y) : ∃ M : ℕ → ℝ, ∀ (n : ℕ) (L₁ r : ℝ) (l : Fin n → Pt), 0 < L₁ → L₁ ≤ r → Adm m Y l → DB M (fun u => Z.kin r (movePts L₁ l u)) 0 := by
  obtain ⟨W, hW⟩ := exists_wt_DB Z hm hY
  obtain ⟨I, hI⟩ := exists_invE_DB (m := m) (Y := Y) hm hY
  obtain ⟨V, hV⟩ := exists_velC_DB (m := m) (Y := Y) hm hY
  let D₂ : ℕ → ℝ := fun N => V N + |mulB (fun N => if N = 0 then ‖(-1 : ℝ)‖ else 0) V N|
  obtain ⟨Q, hQ⟩ := exists_DB_of_compact (f := fun v : Graf.V2 => ‖v‖ ^ 2) (U := Set.univ) (K := Metric.closedBall 0 (D₂ 0)) isOpen_univ (contDiff_norm_sq ℝ).contDiffOn (isCompact_closedBall 0 _) (Set.subset_univ _)
  let T : ℕ → ℝ := fun N => (⌊4 * Y / m⌋₊ : ℕ) * |mulB I (compB Q D₂) N|
  refine ⟨fun N => ((2 ^ 2 ^ ⌊4 * Y / m⌋₊ : ℕ) : ℝ) * |mulB W T N|, fun n L₁ r l hL₁ hr hl => ?_⟩
  refine DB.sum_le Finset.univ (fun a _ => (hW (Fin n) n id Function.injective_id a L₁ r l hL₁ hr hl).mul (DB.sum_le a.parts (fun D hD => ?_) (k := ⌊4 * Y / m⌋₊) ?_)) (card_part_le (Fin n) (hl.card_le hm))
  · refine (hI (Fin n) n id Function.injective_id D L₁ l (a.nonempty_of_mem_parts hD) hl).2.mul ?_
    have h1 : DB D₂ (fun u => velC (movePts L₁ l u) D - velC (movePts L₁ l u) Finset.univ) 0 := by
      have := (hV n D L₁ l hl).add ((DB.const (-1 : ℝ) (0 : Fin n → Pt)).smul (hV n Finset.univ L₁ l hl)).abs
      refine this.congr (Eventually.of_forall fun u => ?_)
      simp [sub_eq_add_neg]
    exact DB.comp (g := fun v : Graf.V2 => ‖v‖ ^ 2) (hQ _ (by simpa using h1.val)) h1
  · exact (a.card_parts_le_card).trans (hl.card_le hm)

end

end IsingCompleteness
