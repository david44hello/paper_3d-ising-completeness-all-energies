-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalKinGeom

/-!
# The kinetic energy of the factors as a symbol

The operator `famOp` of a function of the energies and momenta of the factors is the operator of the symbol that is this function of the sums over the factors (`exists_totals`, from `Calculus.totals`).
On regular vectors only the values on `goods` matter (`qf_famOp_congr`).
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

namespace Kin

/-! ### Energies and momenta of the factors -/

/-- The momentum and the energy of a point as a vector of space-time. -/
noncomputable def toV : Pt →L[ℝ] Vec3 :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp ((ContinuousLinearMap.fst ℝ Graf.V2 Graf.V2).comp (ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2)))).prod
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp ((ContinuousLinearMap.fst ℝ Graf.V2 Graf.V2).comp (ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2)))).prod (ContinuousLinearMap.fst ℝ ℝ (Graf.V2 × Graf.V2)))

theorem toV_apply (p : Pt) : toV p = (p.2.1 0, p.2.1 1, p.1) := rfl

theorem norm_toV_le (p : Pt) : ‖toV p‖ ≤ max ‖p.1‖ ‖p.2.1‖ := by
  rw [toV_apply]
  exact max_le ((PiLp.norm_apply_le p.2.1 0).trans (le_max_right _ _)) (max_le ((PiLp.norm_apply_le p.2.1 1).trans (le_max_right _ _)) (le_max_left _ _))

section
variable {n n' k : ℕ}

/-- The momenta and energies of the factors, for the labels `q`. -/
noncomputable def kap (q : Fin n → Fin k) (l : Fin n → Pt) : Fin k → Vec3 := fun j => ∑ c with q c = j, toV (l c)

theorem sum_toV (D : Finset (Fin n)) (l : Fin n → Pt) : ∑ c ∈ D, toV (l c) = (∑ c ∈ D, (l c).2.1 0, ∑ c ∈ D, (l c).2.1 1, ∑ c ∈ D, (l c).1) := by
  simp only [toV_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.fst_sum, Prod.snd_sum]
  · simp [Prod.snd_sum]

theorem kap_merge {π : Fin n → Fin n'} {l : Fin n → Pt} {l' : Fin n' → Pt} (hM : MergedL π l l') (q : Fin n' → Fin k) : kap (q ∘ π) l = kap q l' := by
  classical
  funext j
  have h : (Finset.univ.filter fun c => (q ∘ π) c = j) = Graf.pre π (Finset.univ.filter fun d => q d = j) := by
    ext c; simp [Graf.mem_pre]
  unfold kap
  rw [h, Graf.sum_pre]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : (∑ c with π c = d, l c).1 = (l' d).1 := by rw [Prod.fst_sum]; exact (hM d).1.symm
  have h2 : (∑ c with π c = d, l c).2.1 = (l' d).2.1 := by rw [Prod.snd_sum, Prod.fst_sum]; exact (hM d).2.1.symm
  rw [← map_sum, toV_apply, toV_apply, h1, h2]

theorem velC_apply (l : Fin n → Pt) (D : Finset (Fin n)) (i : Fin 2) : velC l D i = (∑ c ∈ D, (l c).2.1 i) / ∑ c ∈ D, (l c).1 := by
  have h : (∑ c ∈ D, (l c).2.1) i = ∑ c ∈ D, (l c).2.1 i := map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) _ _
  unfold velC
  rw [PiLp.smul_apply, h, smul_eq_mul, div_eq_inv_mul]

/-- `kinF` is the kinetic energy of the factors. -/
theorem kinF_kap (q : Fin n → Fin k) (l : Fin n → Pt) : kinF (kap q l) = kinO q l := by
  have hs : ∑ i, kap q l i = ∑ c, toV (l c) := Finset.sum_fiberwise _ _ _
  unfold kinF kinO
  rw [hs, sum_toV]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : kap q l j = _ := sum_toV (Finset.univ.filter fun c => q c = j) l
  rw [hj, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply, velC_apply, velC_apply, velC_apply, velC_apply]

/-- The momenta and energies of the factors have uniform bounds. -/
theorem exists_kap_DB {m Y : ℝ} (hm : 0 < m) (hY : m ≤ Y) : ∃ M : ℕ → ℝ, ∀ (n k : ℕ) (q : Fin n → Fin k) (L : ℝ) (l : Fin n → Pt), Adm m Y l → DB M (fun u => kap q (movePts L l u)) 0 := by
  refine ⟨fun N => (⌊4 * Y / m⌋₊ : ℕ) * |if N = 0 then 4 * Y else 1|, fun n k q L l hl => ?_⟩
  let Λ : Fin n → Pt →L[ℝ] (Fin k → Vec3) := fun c => (ContinuousLinearMap.single ℝ (fun _ : Fin k => Vec3) (q c)).comp toV
  have hΛ : ∀ c p, Λ c p = Pi.single (q c) (toV p) := fun c p => rfl
  have hn : ∀ c p, ‖Λ c p‖ ≤ max ‖p.1‖ ‖p.2.1‖ := fun c p => by rw [hΛ, Pi.norm_single]; exact norm_toV_le p
  have h1 : ∀ c ∈ (Finset.univ : Finset (Fin n)), DB (fun N => if N = 0 then 4 * Y else 1) (fun u : Fin n → Pt => Λ c (l c) + (Λ c).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt) c) u) 0 := fun c _ => by
    refine DB.affine _ _ _ ?_ (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_)
    · rw [map_zero, add_zero]
      have h2 := hl.le hm c
      have h3 := hl.pos hm c
      refine (hn c (l c)).trans (max_le ?_ ?_)
      · rw [Real.norm_of_nonneg h3.le]; linarith
      · linarith [(hl.1 c).2]
    · rw [one_mul]
      exact (hn c (u c)).trans ((max_le (norm_pt_le _).1 (norm_pt_le _).2.1).trans (norm_le_pi_norm u c))
  refine (DB.sum_le Finset.univ h1 (by simpa using adm_n_le hl hm)).congr (Eventually.of_forall fun u => ?_)
  have h4 : ∀ c, Λ c (l c) + (Λ c).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt) c) u = Pi.single (q c) (toV (movePts L l u c)) := fun c => by
    change (Pi.single (q c) (toV (l c)) : Fin k → Vec3) + (Pi.single (q c) (toV (u c)) : Fin k → Vec3) = _
    rw [← Pi.single_add]; rfl
  simp only [h4]
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.single_apply, eq_comm (a := j)]
  exact Finset.sum_filter _ _

end

/-! ### The functions of the energies and momenta -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth function with compact support has uniform bounds. -/
theorem exists_DB_of_compactSupport {f : E → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) : ∃ M : ℕ → ℝ, ∀ x, DB M f x := by
  obtain ⟨M, hM⟩ := exists_DB_of_compact (f := f) (U := Set.univ) (K := tsupport f) isOpen_univ hf.contDiffOn hc (Set.subset_univ _)
  refine ⟨fun N => |M N|, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hM x hx).abs
  · have h2 : f =ᶠ[nhds x] fun _ => (0 : F) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy using image_eq_zero_of_notMem_tsupport hy
    exact ((DB.const (0 : F) x).mono (M' := fun N => |M N|) fun N => by simp).congr h2

end

/-- A smooth function with compact support that agrees with the kinetic energy on `goods` and is nowhere larger. -/
theorem exists_kinS {m : ℝ} (hm : 0 < m) (Y : ℝ) (k : ℕ) (hk : 1 ≤ k) : ∃ (h : 𝓢(Fin k → Vec3, ℂ)) (φ : (Fin k → Vec3) → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (∀ κ, hat h κ = (φ κ : ℂ)) ∧
    (∀ κ ∈ goods k m Y, φ κ = kinF κ) ∧ ∀ κ : Fin k → Vec3, (∀ j, 0 ≤ (κ j).2.2) → φ κ ≤ kinF κ := by
  obtain ⟨δ, hδ, hδU⟩ := (goods_compact (k := k) m Y).exists_cthickening_subset_open cones_open (goods_cones hm)
  obtain ⟨b, hb, hr, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (Metric.isOpen_thickening (δ := δ) (E := goods k m Y)) (goods_compact m Y).isClosed (Metric.self_subset_thickening hδ _)
  have hts : tsupport b ⊆ Metric.cthickening δ (goods k m Y) := by
    rw [tsupport, hs]
    exact Metric.closure_thickening_subset_cthickening δ _
  have hbc : HasCompactSupport b := IsCompact.of_isClosed_subset (goods_compact m Y).cthickening (isClosed_tsupport b) hts
  have hsm : ContDiff ℝ (⊤ : ℕ∞) fun κ => b κ * kinF κ := by
    refine contDiff_iff_contDiffAt.2 fun κ => ?_
    by_cases hκ : κ ∈ cones k
    · exact hb.contDiffAt.mul ((kinF_smooth hk).contDiffAt (cones_open.mem_nhds hκ))
    · have h0 : (fun κ => b κ * kinF κ) =ᶠ[nhds κ] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds fun h => hκ (hδU (hts h))] with κ' h
        rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hcs : HasCompactSupport fun κ => b κ * kinF κ := hbc.mul_right
  obtain ⟨h, hh⟩ := exists_hat (fun κ => ((b κ * kinF κ : ℝ) : ℂ)) (Complex.ofRealCLM.contDiff.comp hsm) (hcs.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp))
  refine ⟨h, fun κ => b κ * kinF κ, hsm, hcs, hh, fun κ hκ => ?_, fun κ hκ => ?_⟩
  · change b κ * kinF κ = kinF κ
    rw [(h1 κ).1 hκ, one_mul]
  · exact mul_le_of_le_one_left (kinF_nonneg hκ) (hr (Set.mem_range_self κ)).2

/-- The function `φ` of the energies and momenta of the factors as a function of the configuration, on the components with `1 ≤ k ≤ k₀` factors. -/
noncomputable def momF (φ : ∀ k, (Fin k → Vec3) → ℝ) (k₀ : ℕ) (J : Idx) : LabF J := fun j _ o l =>
  if 1 ≤ Fintype.card (J.ι j) ∧ Fintype.card (J.ι j) ≤ k₀ then φ (Fintype.card (J.ι j)) (kap (Fintype.equivFin (J.ι j) ∘ o) l) else 0

theorem exists_momF_LF {m Y : ℝ} (hm : 0 < m) (hY : m ≤ Y) {φ : ∀ k, (Fin k → Vec3) → ℝ} {k₀ : ℕ} (hφ : ∀ k, 1 ≤ k → k ≤ k₀ → ContDiff ℝ (⊤ : ℕ∞) (φ k) ∧ HasCompactSupport (φ k)) :
    ∃ K : ℕ → ℝ, ∀ (J : Idx) (s L : ℝ), LF m Y K s L 1 (momF φ k₀ J) := by
  have h1 : ∀ k, ∃ M : ℕ → ℝ, 1 ≤ k → k ≤ k₀ → ∀ x, DB M (φ k) x := fun k => by
    by_cases hk : 1 ≤ k ∧ k ≤ k₀
    · obtain ⟨M, hM⟩ := exists_DB_of_compactSupport (hφ k hk.1 hk.2).1 (hφ k hk.1 hk.2).2
      exact ⟨M, fun _ _ => hM⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ hk⟩
  choose M hM using h1
  obtain ⟨V, hV⟩ := exists_kap_DB (m := m) (Y := Y) hm hY
  have hK : ∀ k N, k ≤ k₀ → |compB (M k) V N| ≤ ∑ k ∈ Finset.range (k₀ + 1), |compB (M k) V N| := fun k N hk =>
    Finset.single_le_sum (f := fun k => |compB (M k) V N|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hK0 : ∀ N, 0 ≤ ∑ k ∈ Finset.range (k₀ + 1), |compB (M k) V N| := fun N => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨fun N => ∑ k ∈ Finset.range (k₀ + 1), |compB (M k) V N|, fun J s L => ⟨hK0, zero_le_one, fun w n π o l => ?_, fun w n o l hl => ?_, fun w n n' π o l l' hπ hMe hl hd => ?_⟩⟩
  · unfold momF
    have := kap_merge (mergedL_perm π l) (Fintype.equivFin (J.ι w) ∘ o)
    rw [← this]; rfl
  · unfold momF
    by_cases h : 1 ≤ Fintype.card (J.ι w) ∧ Fintype.card (J.ι w) ≤ k₀
    · simp only [if_pos h]
      refine (DB.comp (hM _ h.1 h.2 _) (hV n _ (Fintype.equivFin (J.ι w) ∘ o) L l hl)).mono fun N => ?_
      rw [mul_one]
      exact (le_abs_self _).trans (hK _ N h.2)
    · simp only [if_neg h]
      refine (DB.const (0 : ℝ) (0 : Fin n → Pt)).mono fun N => ?_
      rw [mul_one]
      split_ifs
      · rw [norm_zero]; exact hK0 N
      · exact hK0 N
  · unfold momF
    have := kap_merge (π := π) hMe (Fintype.equivFin (J.ι w) ∘ o)
    rw [← this]; rfl

/-! ### Forms that depend on the values on `goods` only -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

theorem hat_integrable (h : 𝓢(Fin k → Vec3, ℂ)) (κ : Fin k → Vec3) : Integrable fun a : Fin k → Vec3 => h a * ee (∑ j, mink (κ j) (a j)) := by
  refine h.integrable.norm.mono' (h.continuous.mul (ee_continuous.comp ?_)).aestronglyMeasurable (Eventually.of_forall fun a => by rw [norm_mul, ee_norm, mul_one])
  exact continuous_finset_sum _ fun j _ => HR.continuous_mink.comp (continuous_const.prodMk (continuous_apply j))

/-- If the function of the energies and momenta vanishes on `goods`, the form vanishes on regular vectors. -/
theorem formF_eq_zero (e : ι ≃ Fin k) (g : 𝓢(Fin k → Vec3, ℂ)) {Y : ℝ} (hg : ∀ κ ∈ goods k T.m Y, hat g κ = 0) {v : T.HH ι} (hv : Regular Y v) : formF e g v = 0 := by
  classical
  set LG := ∫ a : Fin k → Vec3, ‖a‖ ^ 1 * ‖g a‖ with hLG
  have hLG0 : 0 ≤ LG := integral_nonneg fun _ => by positivity
  have key : ∀ δ' > 0, ‖formF e g v‖ ≤ δ' * ‖v‖ ^ 2 := fun δ' hδ' => by
    let W : ℝ := 3 * k * LG + 1
    have hW : 0 < W := by positivity
    obtain ⟨n, ℬ, hℬ, hd, hu, hn, hc⟩ := exists_cells T.m Y ∅ (δ := δ' / W) (by positivity)
    have hδ0 : 0 ≤ δ' / W := by positivity
    have hzero : ∀ c : ι → Option (Fin n × Bool), (∃ i, ℬ (c i) ⊆ (goodSet T.m Y)ᶜ) → cellN T ℬ c v = 0 := by
      rintro c ⟨i, hi⟩
      have hG' : MeasurableSet (goodSet T.m Y)ᶜ := (goodSet_closed T.m Y).measurableSet.compl
      have h3 : cellN T ℬ c (atF i (T.E (goodSet T.m Y)ᶜ) v) = cellN T ℬ c v := by
        rw [← ContinuousLinearMap.comp_apply, cellN_atF, E_comp (hℬ _) hG', Set.inter_eq_left.2 hi, ← cellN_update]
      rw [← h3, hv i, map_zero]
    rw [formF_cells hℬ hd hu e g v, norm_cells hℬ hd hu v, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    by_cases hbad : ∃ i, ℬ (c i) ⊆ (goodSet T.m Y)ᶜ
    · rw [hzero c hbad]; simp [formF]
    push Not at hbad
    have hsome : ∀ i, ∃ p, c i = some p := fun i => by
      rcases h3 : c i with _ | p
      · exact absurd (by rw [h3, hn]) (hbad i)
      · exact ⟨p, rfl⟩
    choose p hp using hsome
    have hne : ∀ i, (ℬ (c i)).Nonempty := fun i => by
      by_contra h3
      rw [Set.not_nonempty_iff_eq_empty] at h3
      exact hbad i (by rw [h3]; exact Set.empty_subset _)
    choose b hb using hne
    have hgood : ∀ i, b i ∈ goodSet T.m Y := fun i => by
      have := hb i; rw [hp i] at this; exact (hc (p i).1 (p i).2).1 this
    have hsmall : ∀ i, ∀ κ ∈ ℬ (c i), ‖κ - b i‖ ≤ δ' / W := fun i κ hκ => by
      have h3 := hb i
      rw [hp i] at h3 hκ
      exact (hc (p i).1 (p i).2).2.1 κ hκ (b i) h3
    have eG := formF_on_cell (T := T) hℬ c b hδ0 hsmall e g v
    rw [hg _ fun j => hgood _, zero_mul, sub_zero] at eG
    refine eG.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have h3 : k * (3 * (δ' / W)) * LG = δ' * ((3 * k * LG) / W) := by ring
    rw [h3]
    refine mul_le_of_le_one_right hδ'.le ?_
    rw [div_le_one hW]; simp only [W]; linarith
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  refine (key (ε / (‖v‖ ^ 2 + 1)) (by positivity)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

omit [DecidableEq ι] in
theorem formF_sub (e : ι ≃ Fin k) (h h' : 𝓢(Fin k → Vec3, ℂ)) (v : T.HH ι) : formF e (h - h') v = formF e h v - formF e h' v := by
  unfold formF
  rw [← integral_sub (formF_integrable e h v v) (formF_integrable e h' v v)]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp only [SchwartzMap.sub_apply, sub_mul])

theorem hat_sub (h h' : 𝓢(Fin k → Vec3, ℂ)) (κ : Fin k → Vec3) : hat (h - h') κ = hat h κ - hat h' κ := by
  unfold hat
  rw [← integral_sub (hat_integrable h κ) (hat_integrable h' κ)]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp only [SchwartzMap.sub_apply, sub_mul])

theorem qf_famOp_congr {J : Idx} {k₀ : ℕ} {h h' : ∀ k, 𝓢(Fin k → Vec3, ℂ)} {Y : ℝ} (hh : ∀ k, 1 ≤ k → k ≤ k₀ → ∀ κ ∈ goods k T.m Y, hat (h k) κ = hat (h' k) κ) {v : T.Fam J} (hv : ∀ j, Regular Y (v j)) :
    qf (famOp T J k₀ h) v = qf (famOp T J k₀ h') v := by
  refine (famOp_hasSum J k₀ h v).unique ?_
  have h1 : (fun j => qf (famOpC T J k₀ h j) (v j)) = fun j => qf (famOpC T J k₀ h' j) (v j) := funext fun j => by
    unfold famOpC
    split_ifs with hj
    · rw [qf_multOp, qf_multOp]
      congr 1
      have h2 := formF_eq_zero (Fintype.equivFin (J.ι j)) (h _ - h' _) (fun κ hκ => by rw [hat_sub, hh _ hj.1 hj.2 κ hκ, sub_self]) (hv j)
      rw [formF_sub] at h2
      exact sub_eq_zero.1 h2
    · rfl
  rw [h1]
  exact famOp_hasSum J k₀ h' v

end

/-! ### The components with `k` factors -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

/-- A sum over a part of the indices. -/
theorem hasSum_sub_le {W : Type} (p : W → Prop) {g : W → ℝ} (h0 : ∀ j, 0 ≤ g j) {a b : ℝ} (hf : HasSum (fun j : {j // p j} => g j.1) a) (hg : HasSum g b) : a ≤ b :=
  hasSum_le_inj (fun j : {j // p j} => j.1) Subtype.val_injective (fun c _ => h0 c) (fun _ => le_rfl) hf hg

/-- The components with `k` factors. -/
def subI (J : Idx) (k : ℕ) : Idx := { W := {j : J.W // Fintype.card (J.ι j) = k}, ι := fun j => J.ι j.1, fin := fun _ => inferInstance, dec := fun _ => inferInstance }

/-- The part of a vector in the components with `k` factors. -/
noncomputable def resF {J : Idx} (k : ℕ) (x : T.Fam J) : T.Fam (subI J k) :=
  ⟨fun j => x j.1, memℓp_gen (((lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)).comp_injective Subtype.val_injective)⟩

theorem norm_resF_le {J : Idx} (k : ℕ) (x : T.Fam J) : ‖resF k x‖ ≤ ‖x‖ := by
  have h1 : ‖resF k x‖ ^ 2 ≤ ‖x‖ ^ 2 := hasSum_sub_le (W := J.W) (fun j => Fintype.card (J.ι j) = k) (g := fun j => ‖x j‖ ^ 2) (fun _ => sq_nonneg _) (fam_norm_sq (resF k x)) (fam_norm_sq x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- The regions in the components with `k` factors. -/
def resB {J : Idx} (k : ℕ) (B : Reg J) : Reg (subI J k) := fun j => B j.1

theorem resF_state {J : Idx} (k : ℕ) {c L Y' q : ℝ} {B : Reg J} {x : T.Fam J} (h : IsState Em c L Y' q B x) : IsState Em c L Y' q (resB k B) (resF k x) := by
  obtain ⟨u, hu, hu'⟩ := h.energy
  have hs : Summable fun j : (subI J k).W => ‖Em.emb _ (x j.1) - S.KE ω (B j.1) (Em.emb _ (x j.1))‖ ^ 2 := h.summable.comp_injective Subtype.val_injective
  refine ⟨fun j => h.occupied j.1, ⟨resF k u, fun j => hu j.1, ?_⟩, (norm_resF_le k x).trans h.norm, hs, ?_⟩
  · have h1 : resF k x - resF k u = resF k (x - u) := rfl
    rw [h1]; exact (norm_resF_le k _).trans hu'
  · refine le_trans ?_ h.tail
    exact hasSum_sub_le (W := J.W) (fun j => Fintype.card (J.ι j) = k) (g := fun j => ‖Em.emb _ (x j) - S.KE ω (B j) (Em.emb _ (x j))‖ ^ 2) (fun _ => sq_nonneg _) hs.hasSum h.summable.hasSum

/-- A finite sum over the components with `k` factors. -/
theorem sum_sub_le {J : Idx} (k : ℕ) (y : T.Fam J) (z : T.Fam (subI J k)) (h : ∀ j : (subI J k).W, z j = y j.1) (s : Finset J.W) : ∑ j ∈ s with Fintype.card (J.ι j) = k, ‖y j‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h1 : ∀ s' : Finset (subI J k).W, ∑ j ∈ s', ‖z j‖ ^ 2 ≤ ‖z‖ ^ 2 := fun s' => sum_le_hasSum s' (fun j _ => sq_nonneg _) (fam_norm_sq z)
  rw [← Finset.sum_subtype_eq_sum_filter]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h1 (s.subtype fun j => Fintype.card (J.ι j) = k))
  exact congrArg (fun v => ‖v‖ ^ 2) (h j).symm

variable {P : CalcParam} (𝒞 : Calculus Em P)

/-- A diagonal operator acts in every component by itself. -/
theorem exists_op_at (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (x : T.Fam I) (A : ℝ) (f : LabF I), LF P.m P.Y K s L A f → IsCell L B → ∀ z : I.W,
    𝒞.op L B (dl I f) x z = 𝒞.op L (I := Idx.single (I.ι z)) (J := Idx.single (I.ι z)) (fun _ => B z) (dl (Idx.single (I.ι z)) fun _ n o l => f z n o l) (T.famSingle (Idx.single (I.ι z)) () (x z)) () := by
  classical
  obtain ⟨L₁, h1⟩ := op_local 𝒞 K
  obtain ⟨L₂, h2⟩ := 𝒞.component K
  obtain ⟨L₃, h3⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨max 1 (max L₁ (max L₂ L₃)), le_max_left _ _, fun L hL I B x A f hf hB z => ?_⟩
  have b0 : 1 ≤ L := (le_max_left _ _).trans hL
  have b1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have b2 : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have b3 : L₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have ht : Tame P 𝒞.r₀ L B (dl I f) := h3 L b3 I B _ hB
  have hsym := hf.isSym hs b0
  have he : (dl I f).component z z = dl (Idx.single (I.ι z)) fun _ n o l => f z n o l := by
    funext a b n o t l
    obtain rfl : a = b := Subsingleton.elim (α := Unit) a b
    unfold Sym.component dl Sym.diag
    refine (dite_eq_left rfl).trans ?_
    symm
    exact dite_eq_left rfl
  rw [h1 L b1 B (dl I f) A hsym hB ht z x (T.famSingle I z (x z)) fun w => ?_, h2 L b2 B (dl I f) A z z (x z) hsym hB ht, he]
  · by_cases hw : w = z
    · left
      subst hw
      exact (lp.single_apply_self (E := fun w : I.W => T.HH (I.ι w)) 2 w (x w)).symm
    · right; intro n o t l
      simp only [dl, Sym.diag, dite_eq_right hw]

/-- Functions that vanish on a component. -/
theorem exists_op_vanish (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (x : T.Fam I) (A : ℝ) (f : LabF I), LF P.m P.Y K s L A f → IsCell L B → ∀ z : I.W, (∀ n o l, f z n o l = 0) →
    𝒞.op L B (dl I f) x z = 0 := by
  classical
  obtain ⟨L₁, h1⟩ := op_local 𝒞 K
  obtain ⟨L₃, h3⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨max 1 (max L₁ L₃), le_max_left _ _, fun L hL I B x A f hf hB z hz => ?_⟩
  have b0 : 1 ≤ L := (le_max_left _ _).trans hL
  have b1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have b3 : L₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  rw [h1 L b1 B (dl I f) A (hf.isSym hs b0) hB (h3 L b3 I B _ hB) z x 0 fun w => Or.inr fun n o t l => ?_, map_zero]
  · rfl
  · by_contra h0
    obtain ⟨h4, -⟩ := diag_ne h0
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 h4
    unfold dl Sym.diag at h0
    simp [hz] at h0

theorem hat_kap {ι : Type} [Fintype ι] [DecidableEq ι] {k n : ℕ} (h : 𝓢(Fin k → Vec3, ℂ)) (e : ι ≃ Fin k) (o : Fin n → ι) (l : Fin n → Pt) :
    ∫ a : Fin k → Vec3, h a * Complex.exp (Complex.I * ((∑ i, ((totals o l i).1 * (a (e i)).2.2 - (totals o l i).2.1 0 * (a (e i)).1 - (totals o l i).2.1 1 * (a (e i)).2.1) : ℝ) : ℂ)) = hat h (kap (e ∘ o) l) := by
  unfold hat
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have h1 : ∑ j, mink (kap (e ∘ o) l j) (a j) = ∑ i, ((totals o l i).1 * (a (e i)).2.2 - (totals o l i).2.1 0 * (a (e i)).1 - (totals o l i).2.1 1 * (a (e i)).2.1) := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (Finset.univ.filter fun c => (e ∘ o) c = e i) = Finset.univ.filter fun c => o c = i := by ext c; simp
    have h3 : ∀ j : Fin 2, (∑ c with o c = i, (l c).2.1) j = ∑ c with o c = i, (l c).2.1 j := fun j => map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) _ _
    unfold kap
    rw [h2, sum_toV]
    simp only [mink, totals, h3]
  simp only [h1, ee]

theorem multOp_card {ι : Type} [Fintype ι] (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)) {k : ℕ} (hk : Fintype.card ι = k) : multOp T ((Fintype.equivFin ι).trans (finCongr hk)) (h k) = multOp T (Fintype.equivFin ι) (h (Fintype.card ι)) := by
  subst hk; rfl

theorem kap_card {ι : Type} [Fintype ι] (φ : ∀ k, (Fin k → Vec3) → ℝ) {k n : ℕ} (hk : Fintype.card ι = k) (o : Fin n → ι) (l : Fin n → Pt) :
    φ k (kap (((Fintype.equivFin ι).trans (finCongr hk)) ∘ o) l) = φ (Fintype.card ι) (kap (Fintype.equivFin ι ∘ o) l) := by
  subst hk; rfl

/-- **Functions of the energies and momenta of the factors** are the operators of their symbols. -/
theorem exists_totals {φ : ∀ k, (Fin k → Vec3) → ℝ} {h : ∀ k, 𝓢(Fin k → Vec3, ℂ)} {k₀ : ℕ} (hφ : ∀ k, 1 ≤ k → k ≤ k₀ → ∀ κ, hat (h k) κ = (φ k κ : ℂ)) {K : ℕ → ℝ} {s : ℝ} (hs : P.ε₀ ≤ s) (hK : ∀ (J : Idx) (L : ℝ), LF P.m P.Y K s L 1 (momF φ k₀ J)) :
    ∃ D L₀ : ℝ, 0 ≤ D ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (J : Idx) (B : Reg J) (x : T.Fam J), IsCell L B → IsState Em 1 L (P.Y / 2) 4 B x → |qf (𝒞.op L B (dl J (momF φ k₀ J))) x - qf (famOp T J k₀ h) x| ≤ D / L := by
  classical
  choose Ct Lt ht using fun k => 𝒞.totals k (h k) 1 one_pos 1
  obtain ⟨L₁, hL₁, h1⟩ := exists_op_at 𝒞 K hs
  obtain ⟨L₂, hL₂, h2⟩ := exists_op_vanish 𝒞 K hs
  have hLt : ∀ k ∈ Finset.Icc 1 k₀, Lt k ≤ ∑ k ∈ Finset.Icc 1 k₀, |Lt k| := fun k hk => (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |Lt k|) (fun _ _ => abs_nonneg _) hk)
  have hLt0 : 0 ≤ ∑ k ∈ Finset.Icc 1 k₀, |Lt k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨4 * ∑ k ∈ Finset.Icc 1 k₀, |Ct k| * 4, L₁ + L₂ + ∑ k ∈ Finset.Icc 1 k₀, |Lt k|, by positivity, by linarith, fun L hL J B x hB hx => ?_⟩
  have b1 : L₁ ≤ L := by linarith
  have b2 : L₂ ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hY := P.m_pos.trans_le P.Y_large
  set y : T.Fam J := 𝒞.op L B (dl J (momF φ k₀ J)) x - famOp T J k₀ h x with hy
  -- the components with `k` factors
  have hk : ∀ k ∈ Finset.Icc 1 k₀, ∃ yk : T.Fam (subI J k), ‖yk‖ ≤ |Ct k| * 4 * (1 / L) ∧ ∀ j : (subI J k).W, yk j = y j.1 := fun k hk => by
    obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
    have hcell : IsCell L (resB k B) := fun j => hB j.1
    let f : LabF (subI J k) := fun j n o l => momF φ k₀ J j.1 n o l
    have hf : LF P.m P.Y K s L 1 f := ⟨(hK J L).nn, (hK J L).amp, fun w => (hK J L).perm w.1, fun w => (hK J L).db w.1, fun w => (hK J L).merge w.1⟩
    let e : ∀ w : (subI J k).W, (subI J k).ι w ≃ Fin k := fun w => (Fintype.equivFin (J.ι w.1)).trans (finCongr w.2)
    let D : T.Fam (subI J k) →L[ℂ] T.Fam (subI J k) := lp.mapCLM 2 (fun w => multOp T (e w) (h k)) (integral_nonneg fun _ => norm_nonneg _) fun w => norm_multOp_le (e w) (h k)
    have h3 := ht k L ((hLt k hk).trans (by linarith)) (subI J k) e D (resB k B) (resF k x) (P.Y / 2) 4 (fun u w => rfl) hcell (by linarith) (resF_state k hx)
    have h4 : (Sym.diag (I := subI J k) fun w _ o l => ∫ a : Fin k → Vec3, h k a * Complex.exp (Complex.I * ((∑ i, ((totals o l i).1 * (a (e w i)).2.2 - (totals o l i).2.1 0 * (a (e w i)).1 -
        (totals o l i).2.1 1 * (a (e w i)).2.1) : ℝ) : ℂ))) = dl (subI J k) f := by
      unfold dl
      congr 1
      funext w n o l
      have hw : 1 ≤ Fintype.card (J.ι w.1) ∧ Fintype.card (J.ι w.1) ≤ k₀ := by rw [w.2]; exact ⟨k1, k2⟩
      refine (hat_kap (h k) (e w) o l).trans ?_
      rw [hφ k k1 k2]
      simp only [f, momF, if_pos hw]
      exact congrArg _ (kap_card φ w.2 o l)
    rw [h4] at h3
    refine ⟨𝒞.op L (resB k B) (dl (subI J k) f) (resF k x) - D (resF k x), h3.trans (by rw [Nat.cast_one, Real.rpow_neg_one, one_div]; gcongr; exact le_abs_self (Ct k)), fun j => ?_⟩
    have h5 : 𝒞.op L (resB k B) (dl (subI J k) f) (resF k x) j = 𝒞.op L B (dl J (momF φ k₀ J)) x j.1 :=
      (h1 L b1 (subI J k) (resB k B) (resF k x) 1 f hf hcell j).trans (h1 L b1 J B x 1 _ (hK J L) hB j.1).symm
    have hw : 1 ≤ Fintype.card (J.ι j.1) ∧ Fintype.card (J.ι j.1) ≤ k₀ := by rw [j.2]; exact ⟨k1, k2⟩
    have h6 : D (resF k x) j = famOp T J k₀ h x j.1 := by
      change multOp T (e j) (h k) (x j.1) = famOpC T J k₀ h j.1 (x j.1)
      unfold famOpC
      rw [if_pos hw]
      exact congrArg (fun A : T.HH (J.ι j.1) →L[ℂ] T.HH (J.ι j.1) => A (x j.1)) (multOp_card (T := T) h j.2)
    exact congrArg₂ (fun a b : T.HH (J.ι j.1) => a - b) h5 h6
  choose! yk hyk hyk' using hk
  have hrest : ∀ j, Fintype.card (J.ι j) ∉ Finset.Icc 1 k₀ → y j = 0 := fun j hj => by
    have hw : ¬ (1 ≤ Fintype.card (J.ι j) ∧ Fintype.card (J.ι j) ≤ k₀) := fun h => hj (Finset.mem_Icc.2 h)
    have h5 : famOp T J k₀ h x j = 0 := by
      change famOpC T J k₀ h j (x j) = 0
      unfold famOpC
      rw [if_neg hw]; rfl
    change 𝒞.op L B (dl J (momF φ k₀ J)) x j - famOp T J k₀ h x j = 0
    rw [h5, sub_zero]
    exact h2 L b2 J B x 1 _ (hK J L) hB j fun n o l => if_neg hw
  -- the norm of the difference
  have hsq : ‖y‖ ^ 2 ≤ ∑ k ∈ Finset.Icc 1 k₀, ‖yk k‖ ^ 2 := by
    refine hasSum_le_of_sum_le (fam_norm_sq y) fun s => ?_
    have h7 : ∑ j ∈ s, ‖y j‖ ^ 2 = ∑ j ∈ s with Fintype.card (J.ι j) ∈ Finset.Icc 1 k₀, ‖y j‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h8
      · rfl
      · rw [hrest j h8]; simp
    rw [h7, ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 k₀) (g := fun j => Fintype.card (J.ι j)) fun j hj => (Finset.mem_filter.1 hj).2]
    refine Finset.sum_le_sum fun k hk => ?_
    have h8 : ∑ j ∈ (s.filter fun j => Fintype.card (J.ι j) ∈ Finset.Icc 1 k₀) with Fintype.card (J.ι j) = k, ‖y j‖ ^ 2 ≤ ∑ j ∈ s with Fintype.card (J.ι j) = k, ‖y j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) fun _ _ _ => sq_nonneg _
    exact h8.trans (sum_sub_le k y (yk k) (hyk' k hk) s)
  have hn : ‖y‖ ≤ (∑ k ∈ Finset.Icc 1 k₀, |Ct k| * 4) * (1 / L) := by
    have h8 : ‖y‖ ^ 2 ≤ (∑ k ∈ Finset.Icc 1 k₀, ‖yk k‖) ^ 2 := hsq.trans (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _)
    refine ((pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _) two_ne_zero).1 h8).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk => hyk k hk
  unfold qf
  rw [← Complex.sub_re, ← inner_sub_right]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ((mul_le_mul hx.norm hn (norm_nonneg _) (by norm_num)).trans (le_of_eq ?_)))
  ring

end

end Kin

end IsingCompleteness.Fin6
