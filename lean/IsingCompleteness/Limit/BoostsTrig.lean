-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Trigonometric polynomials

They approximate bounded continuous functions on cubes and stay bounded, and the difference quotients `∏ (e^{ihx_l} - 1) / (ih)` approximate `∏ x_l`.
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators Topology
open MeasureTheory Filter

/-- The character `e^{i t·x}`. -/
noncomputable def chr {d : ℕ} (t x : Fin d → ℝ) : ℂ := Complex.exp (Complex.I * ((∑ l, t l * x l : ℝ) : ℂ))

lemma continuous_chr {d : ℕ} (t : Fin d → ℝ) : Continuous (chr t) := by unfold chr; fun_prop

lemma norm_chr {d : ℕ} (t x : Fin d → ℝ) : ‖chr t x‖ = 1 := by rw [chr, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma chr_add {d : ℕ} (t s x : Fin d → ℝ) : chr (t + s) x = chr t x * chr s x := by
  rw [chr, chr, chr, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
  congr 3
  exact Finset.sum_congr rfl fun l _ => by rw [Pi.add_apply, add_mul]

lemma chr_zero {d : ℕ} (x : Fin d → ℝ) : chr 0 x = 1 := by simp [chr]

lemma chr_neg {d : ℕ} (t x : Fin d → ℝ) : chr (-t) x = star (chr t x) := by
  rw [chr, chr, Complex.star_def, ← Complex.exp_conj]
  simp [Finset.sum_neg_distrib]

/-- The trigonometric polynomials. -/
def trig (d : ℕ) : Submodule ℂ ((Fin d → ℝ) → ℂ) := Submodule.span ℂ (Set.range chr)

lemma chr_mem {d : ℕ} (t : Fin d → ℝ) : chr t ∈ trig d := Submodule.subset_span ⟨t, rfl⟩

lemma trig_mul {d : ℕ} {p q : (Fin d → ℝ) → ℂ} (hp : p ∈ trig d) (hq : q ∈ trig d) : p * q ∈ trig d := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ trig d) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp hq
  · rintro _ _ ⟨t, rfl⟩ ⟨s, rfl⟩
    have : chr t * chr s = chr (t + s) := funext fun x => (chr_add t s x).symm
    rw [this]; exact chr_mem _
  · intro y _; rw [zero_mul]; exact zero_mem _
  · intro x _; rw [mul_zero]; exact zero_mem _
  · intro x y z _ _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro x y z _ _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r x y _ _ h; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  · intro r x y _ _ h; rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

lemma trig_one (d : ℕ) : (1 : (Fin d → ℝ) → ℂ) ∈ trig d := by
  have : (1 : (Fin d → ℝ) → ℂ) = chr 0 := funext fun x => (chr_zero x).symm
  rw [this]; exact chr_mem _

lemma trig_prod {d : ℕ} {α : Type*} (s : Finset α) (p : α → (Fin d → ℝ) → ℂ) (h : ∀ a ∈ s, p a ∈ trig d) : ∏ a ∈ s, p a ∈ trig d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact trig_one d
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact trig_mul (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma trig_star {d : ℕ} {p : (Fin d → ℝ) → ℂ} (hp : p ∈ trig d) : star p ∈ trig d := by
  refine Submodule.span_induction (p := fun x _ => star x ∈ trig d) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨t, rfl⟩
    have : star (chr t) = chr (-t) := funext fun x => (chr_neg t x).symm
    rw [this]; exact chr_mem _
  · rw [star_zero]; exact zero_mem _
  · intro x y _ _ h1 h2; rw [star_add]; exact add_mem h1 h2
  · intro r x _ h; rw [star_smul]; exact Submodule.smul_mem _ _ h

lemma trig_continuous {d : ℕ} {p : (Fin d → ℝ) → ℂ} (hp : p ∈ trig d) : Continuous p := by
  refine Submodule.span_induction (p := fun x _ => Continuous x) ?_ continuous_const ?_ ?_ hp
  · rintro _ ⟨t, rfl⟩; exact continuous_chr t
  · intro x y _ _ h1 h2; exact h1.add h2
  · intro r x _ h; exact h.const_smul r

lemma trig_bounded {d : ℕ} {p : (Fin d → ℝ) → ℂ} (hp : p ∈ trig d) : ∃ C : ℝ, ∀ x, ‖p x‖ ≤ C := by
  refine Submodule.span_induction (p := fun x _ => ∃ C : ℝ, ∀ y, ‖x y‖ ≤ C) ?_ ⟨0, fun x => by simp⟩ ?_ ?_ hp
  · rintro _ ⟨t, rfl⟩; exact ⟨1, fun x => (norm_chr t x).le⟩
  · rintro x y _ _ ⟨C, h1⟩ ⟨C', h2⟩; exact ⟨C + C', fun z => (norm_add_le _ _).trans (add_le_add (h1 z) (h2 z))⟩
  · rintro r x _ ⟨C, h⟩; exact ⟨‖r‖ * C, fun z => by rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (h z) (norm_nonneg r)⟩

/-- The coordinate character. -/
lemma expl_mem {d : ℕ} (l : Fin d) (h : ℝ) : (fun x : Fin d → ℝ => Complex.exp (Complex.I * ((h * x l : ℝ) : ℂ))) ∈ trig d := by
  classical
  have : (fun x : Fin d → ℝ => Complex.exp (Complex.I * ((h * x l : ℝ) : ℂ))) = chr (Pi.single l h) := by
    funext x
    rw [chr, Finset.sum_eq_single l]
    · rw [Pi.single_eq_same]
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, zero_mul]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  rw [this]; exact chr_mem _

/-- The difference quotient of `e^{i t x}` at `t = 0`. -/
noncomputable def quo (h x : ℝ) : ℂ := (Complex.exp (Complex.I * ((h * x : ℝ) : ℂ)) - 1) / (Complex.I * (h : ℂ))

lemma norm_quo_le {h : ℝ} (hh : 0 < h) (x : ℝ) : ‖quo h x‖ ≤ |x| := by
  have hn : ‖Complex.I * (h : ℂ)‖ = h := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  rw [quo, norm_div, hn, div_le_iff₀ hh]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hh, mul_comm]

lemma norm_quo_sub_le {h : ℝ} (hh : 0 < h) (x : ℝ) : ‖quo h x - x‖ ≤ 3 * h * x ^ 2 := by
  have hn : ‖Complex.I * (h : ℂ)‖ = h := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have hne : Complex.I * (h : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hh.ne')
  have h1 : quo h x - x = (Complex.exp (Complex.I * ((h * x : ℝ) : ℂ)) - 1 - Complex.I * ((h * x : ℝ) : ℂ)) / (Complex.I * (h : ℂ)) := by
    rw [quo, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    push_cast; ring
  have hy : ‖Complex.I * ((h * x : ℝ) : ℂ)‖ = h * |x| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
  rw [h1, norm_div, hn, div_le_iff₀ hh]
  have h2 : 3 * h * x ^ 2 * h = 3 * (h * |x|) ^ 2 := by rw [mul_pow, sq_abs]; ring
  rw [h2]
  by_cases hc : h * |x| ≤ 1
  · refine (Complex.norm_exp_sub_one_sub_id_le (hy.trans_le hc)).trans ?_
    rw [hy]; nlinarith [sq_nonneg (h * |x|)]
  · push Not at hc
    refine (norm_sub_le _ _).trans ?_
    rw [hy]
    have h3 := norm_quo_le hh x
    rw [quo, norm_div, hn, div_le_iff₀ hh] at h3
    nlinarith

/-- The trigonometric polynomials that approximate the product of the coordinates. -/
noncomputable def quoP (d : ℕ) (h : ℝ) (x : Fin d → ℝ) : ℂ := ∏ l, quo h (x l)

lemma quoP_mem (d : ℕ) (h : ℝ) : quoP d h ∈ trig d := by
  have h1 : quoP d h = ∏ l, fun x : Fin d → ℝ => quo h (x l) := funext fun x => by rw [quoP, Finset.prod_apply]
  rw [h1]
  refine trig_prod _ _ fun l _ => ?_
  have h2 : (fun x : Fin d → ℝ => quo h (x l)) = (Complex.I * (h : ℂ))⁻¹ • ((fun x : Fin d → ℝ => Complex.exp (Complex.I * ((h * x l : ℝ) : ℂ))) - 1) := by
    funext x
    simp only [quo, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
  rw [h2]
  exact Submodule.smul_mem _ _ (sub_mem (expl_mem l h) (trig_one d))

lemma norm_prod_sub_prod_le {d : ℕ} (s : Finset (Fin d)) (a b : Fin d → ℂ) (y ε : ℝ) (hy : 1 ≤ y) (ha : ∀ l, ‖a l‖ ≤ y) (hb : ∀ l, ‖b l‖ ≤ y)
    (hab : ∀ l, ‖a l - b l‖ ≤ ε) : ‖∏ l ∈ s, a l - ∏ l ∈ s, b l‖ ≤ s.card * ε * y ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hab l)
    have h1 : ∏ m ∈ insert l s, a m - ∏ m ∈ insert l s, b m = a l * (∏ m ∈ s, a m - ∏ m ∈ s, b m) + (a l - b l) * ∏ m ∈ s, b m := by
      rw [Finset.prod_insert hl, Finset.prod_insert hl]; ring
    have h2 : ‖∏ m ∈ s, b m‖ ≤ y ^ s.card := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun m _ => norm_nonneg _) fun m _ => hb m).trans_eq (by simp)
    have h3 : y ^ s.card ≤ y ^ (s.card + 1) := pow_le_pow_right₀ hy (Nat.le_succ _)
    rw [h1, Finset.card_insert_of_notMem hl]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc ‖a l‖ * ‖∏ m ∈ s, a m - ∏ m ∈ s, b m‖ + ‖a l - b l‖ * ‖∏ m ∈ s, b m‖
        ≤ y * (s.card * ε * y ^ s.card) + ε * y ^ s.card := by
          gcongr
          · exact ha l
          · exact hab l
      _ ≤ s.card * ε * y ^ (s.card + 1) + ε * y ^ (s.card + 1) := by
          refine add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h3 hε)
      _ = ((s.card + 1 : ℕ) : ℝ) * ε * y ^ (s.card + 1) := by push_cast; ring

/-- **The product of the coordinates is approximated with a polynomial weight.** -/
lemma norm_quoP_sub_le (d : ℕ) {h : ℝ} (hh : 0 < h) (x : Fin d → ℝ) : ‖quoP d h x - ((∏ l, x l : ℝ) : ℂ)‖ ≤ h * (3 * d * (1 + ‖x‖) ^ (d + 2)) := by
  have hx : ∀ l, |x l| ≤ 1 + ‖x‖ := fun l => by
    have := norm_le_pi_norm x l
    rw [Real.norm_eq_abs] at this
    linarith
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have h2 := norm_prod_sub_prod_le Finset.univ (fun l => quo h (x l)) (fun l => (x l : ℂ)) (1 + ‖x‖) (3 * h * (1 + ‖x‖) ^ 2) h1
    (fun l => (norm_quo_le hh _).trans (hx l)) (fun l => by rw [Complex.norm_real]; exact hx l) (fun l => by
      refine (norm_quo_sub_le hh _).trans ?_
      have : x l ^ 2 ≤ (1 + ‖x‖) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx l) 2
      gcongr)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  rw [quoP, Complex.ofReal_prod]
  refine h2.trans (le_of_eq ?_)
  ring

/-- **Bounded approximation.** A bounded continuous function is close to a trigonometric polynomial on a cube, and the polynomial is bounded by almost the same constant everywhere. -/
theorem exists_trig_approx {d : ℕ} (F : (Fin d → ℝ) → ℂ) (hF : Continuous F) (M : ℝ) (hM : ∀ x, ‖F x‖ ≤ M) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ p ∈ trig d, (∀ x, ‖p x‖ ≤ M + ε) ∧ ∀ x, ‖x‖ ≤ L → ‖p x - F x‖ ≤ ε := by
  classical
  let K := Fin d → Set.Icc (-1 : ℝ) 1
  let b : ℝ := Real.pi / (2 * L)
  have hb : 0 < b := by positivity
  let sn : (Fin d → ℝ) → K := fun x l => ⟨Real.sin (b * x l), Real.neg_one_le_sin _, Real.sin_le_one _⟩
  let H : C(K, ℂ) := ⟨fun s => F fun l => b⁻¹ * Real.arcsin (s l), hF.comp (continuous_pi fun l =>
    continuous_const.mul (Real.continuous_arcsin.comp (continuous_subtype_val.comp (continuous_apply l))))⟩
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { carrier := {φ | (fun x => φ (sn x)) ∈ trig d}
      mul_mem' := fun {φ ψ} h1 h2 => trig_mul h1 h2
      one_mem' := trig_one d
      add_mem' := fun {φ ψ} h1 h2 => (trig d).add_mem h1 h2
      zero_mem' := (trig d).zero_mem
      algebraMap_mem' := fun r => by
        have : (fun x => (algebraMap ℂ C(K, ℂ) r) (sn x)) = r • (1 : (Fin d → ℝ) → ℂ) := by funext x; simp [algebraMap_apply]
        change (fun x => (algebraMap ℂ C(K, ℂ) r) (sn x)) ∈ trig d
        rw [this]; exact Submodule.smul_mem _ r (trig_one d)
      star_mem' := fun {φ} h1 => trig_star h1 }
  have hsep : A.SeparatesPoints := by
    intro s s' hne
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hne
    refine ⟨fun u => ((u l : ℝ) : ℂ), ⟨⟨fun u => ((u l : ℝ) : ℂ), by fun_prop⟩, ?_, rfl⟩, ?_⟩
    · change (fun x : Fin d → ℝ => ((Real.sin (b * x l) : ℝ) : ℂ)) ∈ trig d
      have : (fun x : Fin d → ℝ => ((Real.sin (b * x l) : ℝ) : ℂ)) =
          (2 * Complex.I)⁻¹ • ((fun x : Fin d → ℝ => Complex.exp (Complex.I * ((b * x l : ℝ) : ℂ))) - fun x : Fin d → ℝ => Complex.exp (Complex.I * ((-b * x l : ℝ) : ℂ))) := by
        funext x
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have e0 : ((-b * x l : ℝ) : ℂ) = -((b * x l : ℝ) : ℂ) := by push_cast; ring
        rw [e0, Complex.ofReal_sin, Complex.sin]
        generalize ((b * x l : ℝ) : ℂ) = w
        rw [mul_comm (-w), mul_comm w, mul_inv, Complex.inv_I]
        ring
      rw [this]
      exact Submodule.smul_mem _ _ (sub_mem (expl_mem l b) (expl_mem l (-b)))
    · intro h
      exact hl (Subtype.ext (Complex.ofReal_injective h))
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hH : H ∈ closure (A : Set C(K, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, htop]; trivial
  obtain ⟨φ, hφ, hd⟩ := Metric.mem_closure_iff.1 hH ε hε
  have h1 : ∀ s, ‖φ s - H s‖ ≤ ε := fun s => by
    have := (ContinuousMap.dist_lt_iff hε).1 hd s
    rw [dist_comm, dist_eq_norm] at this
    exact this.le
  refine ⟨fun x => φ (sn x), hφ, fun x => ?_, fun x hx => ?_⟩
  · calc ‖φ (sn x)‖ = ‖H (sn x) + (φ (sn x) - H (sn x))‖ := by rw [add_sub_cancel]
      _ ≤ M + ε := (norm_add_le _ _).trans (add_le_add (hM _) (h1 _))
  · have h2 : H (sn x) = F x := by
      change F _ = F x
      congr 1
      funext l
      have h3 : |x l| ≤ L := (norm_le_pi_norm x l).trans hx
      have h4 : b * L = Real.pi / 2 := by simp only [b]; field_simp
      have h5 := abs_le.1 h3
      change b⁻¹ * Real.arcsin (Real.sin (b * x l)) = x l
      rw [Real.arcsin_sin (by nlinarith) (by nlinarith), inv_mul_cancel_left₀ hb.ne']
    rw [← h2]; exact h1 _

end IsingCompleteness.LimB
