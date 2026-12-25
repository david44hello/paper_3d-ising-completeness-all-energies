-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalTightOne
public import IsingCompleteness.Slow.VirialBase

/-!
# The unsplit part is nearly constant on small cells

Let all points of a factor lie in a cell of the size `lam`, which is much smaller than the scale `ρ`. Then the weight of the partition with one cluster is one, and `fd` is a product of functions of the centres of the factors. It differs from its value `psi` at the position of the cell by a function whose derivatives at the
scale `lam` are at most `C lam / ρ` (`exists_small`).
-/

@[expose] public section

namespace IsingCompleteness.Fin6.Tight
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

/-! ### The weight of one cluster -/

theorem amp_one {Z : Cut} {m Y c C : ℝ} (h : FarH Z m Y c C) {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℝ} (hr : 0 < r) {l : ι → Pt} (hl : IsingCompleteness.Adm m Y l) (hd : ∀ i j, ‖(l i).2.2 - (l j).2.2‖ ≤ c * r)
    {a : Graf.Part ι} (ha : ∀ i j, Graf.Same a i j) : Z.amp r l a = 1 := by
  have h0 : ∀ b, b ≠ a → Z.wt r l b = 0 := fun b hb => by
    have h1 : ∃ i j, ¬ Graf.Same b i j := by
      by_contra h2
      push Not at h2
      exact hb (Graf.part_ext fun i j => ⟨fun _ => ha i j, fun _ => h2 i j⟩)
    obtain ⟨i, j, hij⟩ := h1
    exact h.wt_eq_zero hr hl (hd i j) hij
  have h1 : Z.wt r l a = 1 := by
    have h2 := wt_sum Z hr l
    rwa [Finset.sum_eq_single a (fun b _ hb => h0 b hb) fun h3 => absurd (Finset.mem_univ a) h3] at h2
  unfold Cut.amp
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [h0 b hb]; norm_num) fun h3 => absurd (Finset.mem_univ a) h3, h1]
  norm_num

/-! ### The centre of a cluster -/

/-- The centre of a cluster in units of the scale, relative to a point near it. -/
theorem exists_vec_centre_DB {m Y : ℝ} (hm : 0 < m) (hY : m ≤ Y) (C : ℝ) : ∃ M : ℕ → ℝ, ∀ (ι : Type) [Fintype ι] (n : ℕ) (ρ : ι → Fin n), Function.Injective ρ → Nonempty ι →
    ∀ (z : Graf.V2) (r : ℝ) (l : Fin n → Pt), 0 < r → IsingCompleteness.Adm m Y l → (∀ i, ‖r⁻¹ • (l (ρ i)).2.2 - z‖ ≤ C) → DB M (fun u => r⁻¹ • centre (fun c => movePts r l u (ρ c)) - z) 0 := by
  obtain ⟨I, hI⟩ := exists_invE_DB (m := m) (Y := Y) hm hY
  let E : ℕ → ℝ := fun N => if N = 0 then 2 * Y else 1
  let X : ℕ → ℝ := fun N => if N = 0 then C else 1
  refine ⟨mulB I fun N => (⌊4 * Y / m⌋₊ : ℕ) * |mulB E X N|, fun ι _ n ρ hρ hne z r l hr hl hd => ?_⟩
  obtain ⟨c₀⟩ := hne
  have hX : ∀ c : ι, DB X (fun u : Fin n → Pt => (r⁻¹ • (l (ρ c)).2.2 - z) + (u (ρ c)).2.2) 0 := fun c => by
    refine DB.affine _ ((ContinuousLinearMap.snd ℝ Graf.V2 Graf.V2).comp ((ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt) (ρ c)))) 0 ?_ ?_
    · rw [map_zero, add_zero]; exact hd c
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by rw [one_mul]; exact (norm_pt_le _).2.2.trans (norm_le_pi_norm u (ρ c))
  have hc : (Finset.univ : Finset ι).card ≤ ⌊4 * Y / m⌋₊ := (hl.comp hm hρ).card_le hm
  have h1 := (hI ι n ρ hρ Finset.univ r l ⟨c₀, Finset.mem_univ _⟩ hl).1.smul (DB.sum_le Finset.univ (fun c _ => (DB_energy hm hl r (ρ c)).smul (hX c)) hc)
  refine h1.congr ?_
  have h3 : ∀ᶠ u in nhds (0 : Fin n → Pt), 0 < ∑ c : ι, (movePts r l u (ρ c)).1 := by
    have hcont : Continuous fun u : Fin n → Pt => ∑ c : ι, (movePts r l u (ρ c)).1 := by unfold movePts; fun_prop
    refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
    exact Finset.sum_pos (fun c _ => by simpa [movePts] using hl.pos hm (ρ c)) ⟨c₀, Finset.mem_univ _⟩
  filter_upwards [h3] with u hu
  unfold centre
  set s : ℝ := ∑ c : ι, (movePts r l u (ρ c)).1 with hs
  have h4 : ∀ c : ι, (movePts r l u (ρ c)).1 • ((r⁻¹ • (l (ρ c)).2.2 - z) + (u (ρ c)).2.2) = r⁻¹ • ((movePts r l u (ρ c)).1 • (movePts r l u (ρ c)).2.2) - (movePts r l u (ρ c)).1 • z := fun c => by
    have h5 : (movePts r l u (ρ c)).2.2 = (l (ρ c)).2.2 + r • (u (ρ c)).2.2 := rfl
    have h6 : r⁻¹ • (movePts r l u (ρ c)).2.2 = r⁻¹ • (l (ρ c)).2.2 + (u (ρ c)).2.2 := by rw [h5, smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [smul_comm r⁻¹ (movePts r l u (ρ c)).1, h6]
    module
  simp only [h4, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul, ← hs]
  rw [smul_sub, smul_smul s⁻¹ s, inv_mul_cancel₀ hu.ne', one_smul, smul_comm s⁻¹ r⁻¹]

/-! ### The values on small cells -/

/-- The value of the unsplit part at the position `lam a` of a small cell. -/
noncomputable def psi (Z : Cut) (ρ lam : ℝ) {ι : Type} [Fintype ι] (p a : ι → ℤ × ℤ) : ℝ := ∏ f : (Σ _ : ι, Fin 1), Z.ϖ ((lam / ρ) • ptZ (a f.1) - ptZ (p f.1))

/-- **The unsplit part is nearly constant on small cells.** -/
theorem exists_small {Z : Cut} {P : CalcParam} {c C : ℝ} (h : CutFits Z P c C) (R : ℝ) : ∃ M : ℕ → ℝ, ∀ (ρ lam : ℝ) (I : Idx) (x : (un I).W) (a : (un I).ι x → ℤ × ℤ) (n : ℕ) (o : Fin n → (un I).ι x) (l : Fin n → Pt),
    Function.Surjective o → 0 < lam → lam ≤ ρ → 2 * R * lam < c * ρ → Room P.m P.Y (1 / 6) l → (∀ i, ‖lam⁻¹ • (l i).2.2 - ptZ (a (o i))‖ ≤ R) →
      DB (fun N => lam / ρ * M N) (fun u => fd Z ρ I x n o (movePts lam l u) - (psi Z ρ lam x.2 a : ℂ)) 0 := by
  have hm := P.m_pos
  have hY := P.Y_large
  obtain ⟨V, hV⟩ := exists_DB_of_support Z.smooth Z.support
  obtain ⟨D, hD⟩ := exists_vec_centre_DB hm hY R
  let n₀ := ⌊4 * P.Y / P.m⌋₊
  let G : ℕ → ℝ := compB V (mulB (fun _ => 1) D)
  let H₀ : ℕ → ℝ := fun N => ∑ j ∈ Finset.range (n₀ + 1), |powB G j N|
  refine ⟨fun N => H₀ (N + 1), fun ρ lam I x a n o l ho hlam hle hsmall hl hnear => ?_⟩
  have hρ : 0 < ρ := hlam.trans_le hle
  have hadm := hl.adm hm hY
  set t : Fin n → I.split.ι (unW x) := fun i => unE x (o i) with ht
  have htsurj : Function.Surjective t := (unE x).surjective.comp ho
  set τ : ℝ := lam / ρ with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := (div_le_one hρ).2 hle
  -- the centres of the factors
  let Df : I.split.ι (unW x) → (Fin n → Pt) → Graf.V2 := fun f u => lam⁻¹ • centre (fun i : {i // t i = f} => movePts lam l u i.1) - ptZ (a f.1)
  have hDf : ∀ f, DB D (Df f) 0 := fun f => by
    obtain ⟨i, hi⟩ := htsurj f
    refine hD _ n Subtype.val Subtype.val_injective ⟨⟨i, hi⟩⟩ (ptZ (a f.1)) lam l hlam hadm fun j => ?_
    have h1 : o j.1 = f.1 := congrArg Sigma.fst j.2
    rw [← h1]; exact hnear j.1
  let b : I.split.ι (unW x) → Graf.V2 := fun f => τ • ptZ (a f.1) - ptZ (x.2 f.1)
  let H : (Fin n → Pt) × ℝ → ℝ := fun z => ∏ f, Z.ϖ (b f + z.2 • Df f z.1)
  have hcard : (Finset.univ : Finset (I.split.ι (unW x))).card ≤ n₀ := by
    have h1 := Fintype.card_le_of_surjective t htsurj
    rw [Fintype.card_fin] at h1
    exact h1.trans (adm_n_le hadm hm)
  have hH : ∀ s ∈ Set.uIcc 0 τ, DB H₀ H (0, s) := fun s hs => by
    rw [Set.uIcc_of_le hτ0] at hs
    refine DB.prod_le Finset.univ (fun f _ => ?_) hcard
    have h1 : DB (fun _ => (1 : ℝ)) (fun z : (Fin n → Pt) × ℝ => z.2) (0, s) := by
      have h2 := DB.affine (0 : ℝ) (ContinuousLinearMap.snd ℝ (Fin n → Pt) ℝ) (0, s) (A := 1) (by
        change ‖0 + s‖ ≤ 1
        rw [zero_add, Real.norm_of_nonneg hs.1]; exact hs.2.trans hτ1) Virial.norm_clm_snd_le
      refine (h2.congr (Eventually.of_forall fun z => (zero_add z.2).symm)).mono fun N => by split_ifs <;> exact le_rfl
    have h3 : DB D (fun z : (Fin n → Pt) × ℝ => Df f z.1) (0, s) := Virial.db_clm_right (f := Df f) (x := ((0, s) : (Fin n → Pt) × ℝ)) (ContinuousLinearMap.fst ℝ (Fin n → Pt) ℝ) Virial.norm_clm_fst_le (hDf f)
    exact DB.comp (g := fun y => Z.ϖ (b f + y)) (f := fun z : (Fin n → Pt) × ℝ => z.2 • Df f z.1) ((hV _).shift) (h1.smul h3)
  have h1 := (DB.param_sub hH).ofReal
  have h2 : DB (fun N => τ * H₀ (N + 1)) (fun u => ((H (u, τ) - H (u, 0) : ℝ) : ℂ)) 0 := h1.mono fun N => by rw [abs_of_nonneg hτ0, mul_comm]
  refine h2.congr ?_
  -- near `l` the factors are not split
  have hclose : ∀ i j, o i = o j → ‖(l i).2.2 - (l j).2.2‖ < c * ρ := fun i j hij => by
    refine lt_of_le_of_lt ?_ hsmall
    have e : (l i).2.2 - (l j).2.2 = lam • ((lam⁻¹ • (l i).2.2 - ptZ (a (o i))) - (lam⁻¹ • (l j).2.2 - ptZ (a (o j)))) := by
      rw [hij, sub_sub_sub_cancel_right, ← smul_sub, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg hlam.le]
    have := (norm_sub_le (lam⁻¹ • (l i).2.2 - ptZ (a (o i))) (lam⁻¹ • (l j).2.2 - ptZ (a (o j)))).trans (add_le_add (hnear i) (hnear j))
    nlinarith
  have hcl : ∀ᶠ u in nhds (0 : Fin n → Pt), ∀ i j, o i = o j → ‖(movePts lam l u i).2.2 - (movePts lam l u j).2.2‖ ≤ c * ρ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : o i = o j
    · have hcont : Continuous fun u : Fin n → Pt => ‖(movePts lam l u i).2.2 - (movePts lam l u j).2.2‖ := by unfold movePts; fun_prop
      have h0 : ‖(movePts lam l 0 i).2.2 - (movePts lam l 0 j).2.2‖ < c * ρ := by simpa [movePts] using hclose i j hij
      have h1 : ∀ᶠ u in nhds (0 : Fin n → Pt), ‖(movePts lam l u i).2.2 - (movePts lam l u j).2.2‖ < c * ρ := hcont.continuousAt.eventually (gt_mem_nhds h0)
      exact h1.mono fun u hu _ => hu.le
    · exact Eventually.of_forall fun u h' => absurd h' hij
  filter_upwards [hcl, Virial.eventually_adm (L := lam) hadm] with u hu1 hu2
  have hlab : Lab x.1 (unW x) o t := ⟨rfl, fun _ => rfl, htsurj, ho⟩
  have e1 : fd Z ρ I x n o (movePts lam l u) = (Z.sv ρ t (unW x).2.2 (movePts lam l u) : ℂ) := splitSym_of_lab hlab _
  have e2 : Z.sv ρ t (unW x).2.2 (movePts lam l u) = H (u, τ) := by
    unfold Cut.sv
    refine (congrArg (· * _) (Finset.prod_eq_one fun i _ => ?_)).trans ((one_mul _).trans ?_)
    · rw [amp_one h.farH hρ (hu2.comp hm Subtype.val_injective) (fun j j' => hu1 j.1 j'.1 (j.2.trans j'.2.symm))]
      · change (Real.sqrt ((1 : ℕ).factorial : ℝ))⁻¹ * 1 = 1
        simp
      · intro j j'
        refine (Graf.same_kerPart _ _ _).2 ?_
        have h3 : o j.1 = o j'.1 := j.2.trans j'.2.symm
        change unE x (o j.1) = unE x (o j'.1)
        rw [h3]
    have e3 : τ * lam⁻¹ = ρ⁻¹ := by rw [hτ]; field_simp
    have e5 : ∀ f : I.split.ι (unW x), ρ⁻¹ • centre (fun i : {i // t i = f} => movePts lam l u i.1) - ptZ (x.2 f.1) = b f + τ • Df f u := fun f => by
      simp only [b, Df]
      rw [smul_sub, smul_smul, e3]; abel
    exact Finset.prod_congr rfl fun f _ => congrArg Z.ϖ (e5 f)
  have e4 : H (u, 0) = psi Z ρ lam x.2 a := by
    refine Finset.prod_congr rfl fun f _ => ?_
    change Z.ϖ (b f + (0 : ℝ) • Df f u) = _
    rw [zero_smul, add_zero]
  rw [e1, e2, ← e4]
  push_cast; rfl

/-! ### The squares of the values add up to at most one -/

theorem psi_sq_sum (Z : Cut) (ρ lam : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℤ × ℤ) (X : Finset (ι → ℤ × ℤ)) : ∑ p ∈ X, psi Z ρ lam p a ^ 2 ≤ 1 := by
  have h1 : ∀ p : ι → ℤ × ℤ, psi Z ρ lam p a ^ 2 = ∏ i, Z.ϖ ((lam / ρ) • ptZ (a i) - ptZ (p i)) ^ 2 := fun p => by
    unfold psi
    rw [Fintype.prod_sigma, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by simp
  have h2 := hasSum_prod_fin (fun i z => Z.ϖ ((lam / ρ) • ptZ (a i) - ptZ z) ^ 2) (fun _ => 1) (fun i => nearZ2 2 ((lam / ρ) • ptZ (a i))) (fun i z hz => window_eq_zero Z _ z hz) fun i => hasSum_window Z _
  rw [Finset.prod_const_one] at h2
  simp only [h1]
  exact sum_le_hasSum X (fun p _ => Finset.prod_nonneg fun i _ => sq_nonneg _) h2

end IsingCompleteness.Fin6.Tight
