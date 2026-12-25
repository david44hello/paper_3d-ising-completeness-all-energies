-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsFun

/-!
# The increasing function of the configuration

With `ρ = ∑_ε R_ε` and the motion `x ↦ (1 - h) x + h p / E` the function `g = ρ + der ρ` has the derivative `∂² ρ ≥ 0`, it is bounded above, and it tends to `-∞` for large velocities. So `Θ (g + A)`, with a smooth nondecreasing function `Θ` that
vanishes on the negative numbers, is a bounded function with bounded support that does not decrease (`obs_of`), and its derivative is at least `∂² ρ` on any given bounded set.
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter

theorem nat_le_infty (N : ℕ) : (N : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top

theorem two_le_infty : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := nat_le_infty 2

/-! ### Derivatives along the motion where all energies are positive -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {f : (Fin n → Pt) → E}

theorem moved_smooth (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (OS n)) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin n → Pt) => f (adv z.1 z.2)) (univ ×ˢ OS n) :=
  hf.comp adv_smooth fun _ hz => hz.2

theorem line_smooth (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (OS n)) {l : Fin n → Pt} (hl : l ∈ OS n) : ContDiff ℝ (⊤ : ℕ∞) fun r : ℝ => f (adv r l) := by
  rw [← contDiffOn_univ]
  exact (moved_smooth hf).comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨mem_univ _, hl⟩

theorem der_smooth (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (OS n)) : ContDiffOn ℝ (⊤ : ℕ∞) (der f) (OS n) := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ OS n) := isOpen_univ.prod os_open
  have h1 := moved_smooth hf
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (pder fun z : ℝ × (Fin n → Pt) => f (adv z.1 z.2)) (univ ×ˢ OS n) :=
    (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : Fin n → Pt))).contDiff.comp_contDiffOn (h1.fderiv_of_isOpen hO (by exact_mod_cast le_top))
  refine ContDiffOn.congr (f := fun l => pder (fun z : ℝ × (Fin n → Pt) => f (adv z.1 z.2)) (0, l)) ?_ fun l hl => ?_
  · exact h2.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hl => ⟨mem_univ _, hl⟩
  · have h3 : DifferentiableAt ℝ (fun z : ℝ × (Fin n → Pt) => f (adv z.1 z.2)) (0, l) := (h1.contDiffAt (hO.mem_nhds ⟨mem_univ _, hl⟩)).differentiableAt (by simp)
    exact (h3.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) l))).deriv

/-- The function `g = ρ + der ρ` along the motion. -/
theorem plus_der (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (OS n)) {l : Fin n → Pt} (hl : l ∈ OS n) :
    (∀ r, f (adv r l) + der f (adv r l) = f (adv r l) + (1 - r) • deriv (fun r : ℝ => f (adv r l)) r) ∧ der (fun l => f l + der f l) l = iteratedDeriv 2 (fun r : ℝ => f (adv r l)) 0 := by
  have hs := line_smooth hf hl
  have h1 : ∀ r, der f (adv r l) = (1 - r) • deriv (fun r : ℝ => f (adv r l)) r := fun r => der_adv (hs.contDiffAt.differentiableAt (by simp))
  refine ⟨fun r => by rw [h1], ?_⟩
  set φ : ℝ → E := fun r : ℝ => f (adv r l) with hφ
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.1 hs).2
  have h2 : HasDerivAt φ (deriv φ 0) 0 := (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have h3 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 := (hd.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have h4 : HasDerivAt (fun r : ℝ => 1 - r) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have h5 := h2.fun_add (h4.fun_smul h3)
  have h6 : (fun r : ℝ => f (adv r l) + der f (adv r l)) = fun r => φ r + (1 - r) • deriv φ r := funext fun r => by rw [h1]
  have h7 : iteratedDeriv 2 φ 0 = deriv (deriv φ) 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [der, h6, h5.deriv, h7]
  module

end

/-! ### A smooth ramp -/

/-- Zero on the negative numbers, `y` for `y ≥ 1`. -/
noncomputable def ramp (y : ℝ) : ℝ := y * Real.smoothTransition y

theorem ramp_smooth : ContDiff ℝ (⊤ : ℕ∞) ramp := contDiff_id.mul Real.smoothTransition.contDiff

theorem ramp_zero {y : ℝ} (hy : y ≤ 0) : ramp y = 0 := by rw [ramp, Real.smoothTransition.zero_of_nonpos hy, mul_zero]

theorem ramp_deriv (y : ℝ) : 0 ≤ deriv ramp y ∧ (1 ≤ y → 1 ≤ deriv ramp y) := by
  have h1 : DifferentiableAt ℝ Real.smoothTransition y := (Real.smoothTransition.contDiffAt (n := ⊤)).differentiableAt (by simp)
  have h2 : HasDerivAt ramp (1 * Real.smoothTransition y + y * deriv Real.smoothTransition y) y := (hasDerivAt_id y).mul h1.hasDerivAt
  have h3 : 0 ≤ deriv Real.smoothTransition y := Real.smoothTransition.monotone.deriv_nonneg
  rw [h2.deriv, one_mul]
  refine ⟨?_, fun hy => ?_⟩
  · rcases le_total 0 y with hy | hy
    · exact add_nonneg (Real.smoothTransition.nonneg y) (mul_nonneg hy h3)
    · have h4 : deriv Real.smoothTransition y = 0 ∨ 0 = y := by
        rcases hy.lt_or_eq with hy | hy
        · left
          have : Real.smoothTransition =ᶠ[nhds y] fun _ => 0 := by
            filter_upwards [gt_mem_nhds hy] with z hz using Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
          rw [this.deriv_eq, deriv_const]
        · exact Or.inr hy.symm
      rcases h4 with h4 | h4
      · rw [h4, mul_zero, add_zero]
        exact Real.smoothTransition.nonneg y
      · rw [← h4, zero_mul, add_zero]
        exact Real.smoothTransition.nonneg _
  · rw [Real.smoothTransition.one_of_one_le hy]
    have := mul_nonneg (zero_le_one.trans hy) h3
    linarith

/-! ### The function `ρ` -/

/-- The parameters of `ρ`: the noise, its strength, the resolutions, and a factor for the positions. -/
structure GP where
  θ : Graf.Noise
  σ : ℝ
  εs : Finset ℝ
  a : ℝ
  σ_pos : 0 < σ
  pos : ∀ ε ∈ εs, 0 < ε
  ne : εs.Nonempty
  a_pos : 0 < a
  a_le : a ≤ 1

/-- Points at distance at most `r` may be merged in all functions `R`. -/
def GP.Merges (G : GP) (P : CalcParam) (r : ℝ) : Prop := ∀ ε ∈ G.εs, ∀ (n n' : ℕ) (π : Fin n → Fin n') (E : Fin n → ℝ) (k : Fin n → Graf.V2) (E' : Fin n' → ℝ) (k' : Fin n' → Graf.V2), Function.Surjective π →
  (∀ c, P.m / 2 ≤ E c) → ∑ c, E c ≤ 2 * P.Y → Graf.Merged π E k E' k' → (∀ c c', π c = π c' → ‖Graf.pos E k c - Graf.pos E k c'‖ ≤ r) → Graf.R G.θ ε G.σ E k = Graf.R G.θ ε G.σ E' k'

/-- The energies of the points. -/
def en {n : ℕ} (l : Fin n → Pt) : Fin n → ℝ := fun c => (l c).1

/-- The vectors `a E x` of the points. -/
noncomputable def kk (a : ℝ) {n : ℕ} (l : Fin n → Pt) : Fin n → Graf.V2 := fun c => (l c).1 • (a • (l c).2.2)

/-- The directions `a (p - E x)` of the motion. -/
noncomputable def dd (a : ℝ) {n : ℕ} (l : Fin n → Pt) : Fin n → Graf.V2 := fun c => a • ((l c).2.1 - (l c).1 • (l c).2.2)

/-- `ρ = ∑_ε R_ε`. -/
noncomputable def GP.rho (G : GP) (n : ℕ) (l : Fin n → Pt) : ℝ := ∑ ε ∈ G.εs, Graf.R G.θ ε G.σ (en l) (kk G.a l)

/-- `g = ρ + der ρ`. -/
noncomputable def GP.g (G : GP) (n : ℕ) (l : Fin n → Pt) : ℝ := G.rho n l + der (G.rho n) l

/-- `∂² ρ` in the direction of the motion. -/
noncomputable def GP.Q (G : GP) (n : ℕ) (l : Fin n → Pt) : ℝ := ∑ ε ∈ G.εs, iteratedDeriv 2 (fun s : ℝ => Graf.R G.θ ε G.σ (en l) (kk G.a l + s • dd G.a l)) 0

section
variable (G : GP) {P : CalcParam} {n n' : ℕ}

theorem kk_adv (a r : ℝ) {l : Fin n → Pt} (hl : l ∈ OS n) : kk a (adv r l) = kk a l + r • dd a l := by
  funext c
  have h : (l c).1 ≠ 0 := (hl c).ne'
  simp only [kk, dd, adv, Pi.add_apply, Pi.smul_apply, smul_add, smul_sub, smul_smul]
  have h1 : (l c).1 * (a * (r * (l c).1⁻¹)) = r * a := by field_simp
  rw [h1]
  module

theorem en_smooth : ContDiff ℝ (⊤ : ℕ∞) fun l : Fin n → Pt => en l := by
  refine contDiff_pi.2 fun c => ?_
  have h0 : ContDiff ℝ (⊤ : ℕ∞) fun l : Fin n → Pt => l c := by fun_prop
  exact h0.fst

theorem kk_smooth (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun l : Fin n → Pt => kk a l := by
  refine contDiff_pi.2 fun c => ?_
  have h0 : ContDiff ℝ (⊤ : ℕ∞) fun l : Fin n → Pt => l c := by fun_prop
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun l : Fin n → Pt => a • (l c).2.2 := contDiff_const.fun_smul h0.snd.snd
  exact h0.fst.fun_smul h1

seal Graf.R in
theorem R_smooth_l {ε : ℝ} (hε : 0 < ε) : ContDiffOn ℝ (⊤ : ℕ∞) (fun l : Fin n → Pt => Graf.R G.θ ε G.σ (en l) (kk G.a l)) (OS n) := by
  have h1 := Graf.R_smooth G.θ (ι := Fin n) ε G.σ hε G.σ_pos
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun l : Fin n → Pt => (en l, kk G.a l) := en_smooth.prodMk (kk_smooth G.a)
  have h3 : MapsTo (fun l : Fin n → Pt => (en l, kk G.a l)) (OS n) {x : (Fin n → ℝ) × (Fin n → Graf.V2) | ∀ c, 0 < x.1 c} := fun l hl c => hl c
  exact h1.comp h2.contDiffOn h3

theorem rho_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (G.rho n) (OS n) := ContDiffOn.sum fun ε hε => R_smooth_l G (G.pos ε hε)

theorem g_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (G.g n) (OS n) := (rho_smooth G).add (der_smooth (rho_smooth G))

theorem rho_line {l : Fin n → Pt} (hl : l ∈ OS n) (r : ℝ) : G.rho n (adv r l) = ∑ ε ∈ G.εs, Graf.R G.θ ε G.σ (en l) (kk G.a l + r • dd G.a l) := by
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [kk_adv G.a r hl]
  rfl

theorem R_line_smooth {ε : ℝ} (hε : 0 < ε) {l : Fin n → Pt} (hl : l ∈ OS n) : ContDiff ℝ (⊤ : ℕ∞) fun r : ℝ => Graf.R G.θ ε G.σ (en l) (kk G.a l + r • dd G.a l) := by
  have h1 := line_smooth (R_smooth_l G (n := n) hε) hl
  have h2 : (fun r : ℝ => Graf.R G.θ ε G.σ (en (adv r l)) (kk G.a (adv r l))) = fun r : ℝ => Graf.R G.θ ε G.σ (en l) (kk G.a l + r • dd G.a l) := funext fun r => by
    rw [kk_adv G.a r hl]
    rfl
  rw [← h2]
  exact h1

/-- **The derivative of `g` along the motion** is `∂² ρ`. -/
theorem der_g {l : Fin n → Pt} (hl : l ∈ OS n) : der (G.g n) l = G.Q n l := by
  refine (plus_der (rho_smooth G (n := n)) hl).2.trans ?_
  have h1 : (fun r : ℝ => G.rho n (adv r l)) = fun r => ∑ ε ∈ G.εs, Graf.R G.θ ε G.σ (en l) (kk G.a l + r • dd G.a l) := funext fun r => rho_line G hl r
  rw [h1, iteratedDeriv_fun_sum fun ε hε => ((R_line_smooth G (G.pos ε hε) hl).contDiffAt.of_le two_le_infty)]
  rfl

theorem Q_nonneg {l : Fin n → Pt} (hl : l ∈ OS n) : 0 ≤ G.Q n l := by
  refine Finset.sum_nonneg fun ε hε => le_trans ?_ (Graf.R_deriv2 G.θ ε G.σ (G.pos ε hε) G.σ_pos (en l) hl (kk G.a l) (dd G.a l))
  refine Finset.sum_nonneg fun a _ => mul_nonneg (Graf.weight_nonneg _ _ _ _ _ _) (Finset.sum_nonneg fun C _ => ?_)
  exact div_nonneg (by positivity) (Finset.sum_nonneg fun c _ => (hl c).le)

/-- `ρ` along the motion is a convex function. -/
theorem rho_convex {l : Fin n → Pt} (hl : l ∈ OS n) : ConvexOn ℝ univ fun r : ℝ => G.rho n (adv r l) := by
  have h1 : (fun r : ℝ => G.rho n (adv r l)) = fun r => ∑ ε ∈ G.εs, Graf.R G.θ ε G.σ (en l) (kk G.a l + r • dd G.a l) := funext fun r => rho_line G hl r
  rw [h1]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ε _ => ?_
  have h2 := (Graf.R_convex G.θ ε G.σ (en l) hl).2 (mem_univ (kk G.a l + x • dd G.a l)) (mem_univ (kk G.a l + y • dd G.a l)) ha hb hab
  have h3 : a • (kk G.a l + x • dd G.a l) + b • (kk G.a l + y • dd G.a l) = kk G.a l + (a * x + b * y) • dd G.a l := by
    have : kk G.a l = (a + b) • kk G.a l := by rw [hab, one_smul]
    conv_rhs => rw [this]
    module
  rw [h3] at h2
  exact h2

theorem admissible {l : Fin n → Pt} (hl : l ∈ RS P n) : Graf.Admissible (P.m / 2) (2 * P.Y) (en l) := by
  have hm := P.m_pos
  have hY : 0 < P.Y := hm.trans_le P.Y_large
  refine ⟨fun c => ?_, ?_⟩
  · have := rs_low hl c
    change P.m / 2 ≤ (l c).1
    linarith
  · have := hl.2
    change ∑ c, (l c).1 ≤ _
    linarith

/-- `ρ` differs from the energy of the single points by a bounded function. -/
theorem rho_near (P : CalcParam) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ l ∈ RS P n, |G.rho n l - G.εs.card * (G.a ^ 2 * ∑ c, (l c).1 * ‖(l c).2.2‖ ^ 2)| ≤ C := by
  have hm := P.m_pos
  obtain ⟨C, hC⟩ := Graf.R_symbol G.θ (P.m / 2) (2 * P.Y) G.σ (by linarith) (by linarith [P.Y_large]) G.σ_pos 0
  refine ⟨∑ ε ∈ G.εs, ε ^ 2 * |C|, Finset.sum_nonneg fun _ _ => by positivity, fun n l hl => ?_⟩
  have h1 : G.rho n l - G.εs.card * (G.a ^ 2 * ∑ c, (l c).1 * ‖(l c).2.2‖ ^ 2) = ∑ ε ∈ G.εs, (Graf.R G.θ ε G.σ (en l) (kk G.a l) - G.a ^ 2 * ∑ c, (l c).1 * ‖(l c).2.2‖ ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ε hε => ?_)
  have hε0 := G.pos ε hε
  have h2 := hC (Fin n) ε (en l) (fun c => G.a • (l c).2.2) hε0 (admissible hl)
  rw [norm_iteratedFDeriv_zero] at h2
  simp only [Pi.zero_apply, smul_zero, add_zero] at h2
  have h3 : ∑ c, en l c * ‖G.a • (l c).2.2‖ ^ 2 = G.a ^ 2 * ∑ c, (l c).1 * ‖(l c).2.2‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [norm_smul, Real.norm_of_nonneg G.a_pos.le]
    simp only [en]
    ring
  rw [h3, norm_mul, norm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ ε ^ 2), inv_mul_le_iff₀ (by positivity)] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (le_abs_self C) (by positivity))

/-- **`g` tends to `-∞` for large velocities.** -/
theorem g_upper (P : CalcParam) : ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ ∀ n, ∀ l ∈ RS P n, ∀ c, G.g n l ≤ C - c₁ * ‖(l c).2.2‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := rho_near G P
  have hm := P.m_pos
  have hY : 0 < P.Y := hm.trans_le P.Y_large
  have hcard : 0 < (G.εs.card : ℝ) := by exact_mod_cast G.ne.card_pos
  set A := (G.εs.card : ℝ) * G.a ^ 2 with hA
  have hA0 : 0 < A := mul_pos hcard (pow_pos G.a_pos 2)
  refine ⟨A * (P.m / 8), 3 * C + 4 * A * (2 * P.Y), by positivity, by positivity, fun n l hl c => ?_⟩
  have hos := rs_sub_os hl
  have hs := line_smooth (rho_smooth G (n := n)) hos
  have h1 : G.g n l = G.rho n l + deriv (fun r : ℝ => G.rho n (adv r l)) 0 := rfl
  have h2 := (rho_convex G hos).deriv_le_slope (mem_univ 0) (mem_univ (1 / 2)) (by norm_num) (hs.contDiffAt.differentiableAt (by simp))
  rw [slope_def_field, adv_zero] at h2
  have h3 := (abs_le.1 (hC n (adv (1 / 2) l) (adv_mem_iff.2 hl))).2
  have h4 := (abs_le.1 (hC n l hl)).1
  have h2' : (G.rho n (adv (1 / 2) l) - G.rho n l) / (1 / 2 - 0) = 2 * (G.rho n (adv (1 / 2) l) - G.rho n l) := by ring
  rw [h2'] at h2
  have h5 : G.g n l ≤ 2 * G.rho n (adv (1 / 2) l) - G.rho n l := by
    rw [h1]
    linarith
  have h6 : ∀ c, (l c).1 * ‖(adv (1 / 2) l c).2.2‖ ^ 2 * 2 - (l c).1 * ‖(l c).2.2‖ ^ 2 ≤ (l c).1 * 4 - (l c).1 * (‖(l c).2.2‖ ^ 2 / 4) := fun c => by
    have e1 : (adv (1 / 2) l c).2.2 = (1 / 2 : ℝ) • (l c).2.2 + (1 / 2 : ℝ) • ((l c).1⁻¹ • (l c).2.1) := by
      simp only [adv, smul_smul]
      norm_num
    have e2 : ‖(adv (1 / 2) l c).2.2‖ ≤ 1 / 2 * ‖(l c).2.2‖ + 7 / 12 := by
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have := rs_vel hl c
      norm_num
      linarith
    have e3 : ‖(adv (1 / 2) l c).2.2‖ ^ 2 ≤ (1 / 2 * ‖(l c).2.2‖ + 7 / 12) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e2 2
    have e4 : (1 / 2 * ‖(l c).2.2‖ + 7 / 12) ^ 2 * 2 - ‖(l c).2.2‖ ^ 2 ≤ 4 - ‖(l c).2.2‖ ^ 2 / 4 := by nlinarith [sq_nonneg (‖(l c).2.2‖ - 7 / 3)]
    have e5 := hos c
    have e6 : ‖(adv (1 / 2) l c).2.2‖ ^ 2 * 2 - ‖(l c).2.2‖ ^ 2 ≤ 4 - ‖(l c).2.2‖ ^ 2 / 4 := by linarith
    have := mul_le_mul_of_nonneg_left e6 e5.le
    linarith
  have h7 : 2 * ∑ c, ((adv (1 / 2) l c).1 * ‖(adv (1 / 2) l c).2.2‖ ^ 2) - ∑ c, (l c).1 * ‖(l c).2.2‖ ^ 2 ≤ 4 * (2 * P.Y) - P.m / 8 * ‖(l c).2.2‖ ^ 2 := by
    have e1 : 2 * ∑ c, ((adv (1 / 2) l c).1 * ‖(adv (1 / 2) l c).2.2‖ ^ 2) - ∑ c, (l c).1 * ‖(l c).2.2‖ ^ 2 = ∑ c, ((l c).1 * ‖(adv (1 / 2) l c).2.2‖ ^ 2 * 2 - (l c).1 * ‖(l c).2.2‖ ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      change 2 * ((l c).1 * _) = _
      ring
    rw [e1]
    refine (Finset.sum_le_sum fun c _ => h6 c).trans ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have e2 : ∑ c, (l c).1 ≤ 2 * P.Y := (admissible hl).2
    have e3 : (l c).1 * (‖(l c).2.2‖ ^ 2 / 4) ≤ ∑ c, (l c).1 * (‖(l c).2.2‖ ^ 2 / 4) := Finset.single_le_sum (f := fun c => (l c).1 * (‖(l c).2.2‖ ^ 2 / 4)) (fun c _ => mul_nonneg (hos c).le (by positivity)) (Finset.mem_univ c)
    have e4 : P.m / 2 * (‖(l c).2.2‖ ^ 2 / 4) ≤ (l c).1 * (‖(l c).2.2‖ ^ 2 / 4) := mul_le_mul_of_nonneg_right ((admissible hl).1 c) (by positivity)
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hA0.le
  have h9 : (G.εs.card : ℝ) * (G.a ^ 2 * ∑ c, (adv (1 / 2) l c).1 * ‖(adv (1 / 2) l c).2.2‖ ^ 2) = A * ∑ c, ((adv (1 / 2) l c).1 * ‖(adv (1 / 2) l c).2.2‖ ^ 2) := by rw [hA]; ring
  have h10 : (G.εs.card : ℝ) * (G.a ^ 2 * ∑ c, (l c).1 * ‖(l c).2.2‖ ^ 2) = A * ∑ c, (l c).1 * ‖(l c).2.2‖ ^ 2 := by rw [hA]; ring
  rw [h9] at h3
  rw [h10] at h4
  nlinarith

/-- `g` is bounded on bounded sets. -/
theorem g_bdd (P : CalcParam) (K₁ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ l ∈ RS P n, (∀ c, ‖(l c).2.2‖ ≤ K₁) → |G.g n l| ≤ C := by
  refine unifN (P := P) (fun n l C => (∀ c, ‖(l c).2.2‖ ≤ K₁) → |G.g n l| ≤ C) (fun _ _ _ _ h h' h0 => (h' h0).trans h) fun n => ?_
  obtain ⟨C, hC⟩ := (cb_bs (P := P) (g_smooth G (n := n)) (K₁ + 1)).2 0
  refine ⟨C, fun l hl h => ?_⟩
  have := hC l ⟨hl, fun c => (h c).trans_lt (lt_add_one K₁)⟩
  rwa [norm_iteratedFDeriv_zero] at this

theorem merged_kk (a : ℝ) {π : Fin n → Fin n'} {l : Fin n → Pt} {l' : Fin n' → Pt} (h : MergedPts π l l') : Graf.Merged π (en l) (kk a l) (en l') (kk a l') := by
  refine ⟨fun j => (h j).1, fun j => ?_⟩
  simp only [kk, smul_comm _ a]
  rw [(h j).2.2, Finset.smul_sum]

theorem pos_kk (a : ℝ) {l : Fin n → Pt} (hl : l ∈ OS n) (c : Fin n) : Graf.pos (en l) (kk a l) c = a • (l c).2.2 := by
  simp only [Graf.pos, en, kk, smul_smul]
  rw [inv_mul_cancel_left₀ (hl c).ne']

theorem rho_merge {r : ℝ} (hG : G.Merges P r) {π : Fin n → Fin n'} (hπ : Function.Surjective π) {l : Fin n → Pt} {l' : Fin n' → Pt} (hm : MergedPts π l l') (hl : l ∈ RS P n)
    (hd : ∀ c c', π c = π c' → ‖(l c).2.2 - (l c').2.2‖ ≤ r) : G.rho n l = G.rho n' l' := by
  refine Finset.sum_congr rfl fun ε hε => hG ε hε n n' π _ _ _ _ hπ (admissible hl).1 (admissible hl).2 (merged_kk G.a hm) fun c c' hc => ?_
  rw [pos_kk G.a (rs_sub_os hl), pos_kk G.a (rs_sub_os hl), ← smul_sub, norm_smul, Real.norm_of_nonneg G.a_pos.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) G.a_le).trans (hd c c' hc)

theorem g_merge {r : ℝ} (hr : P.ε₀ < r) (hG : G.Merges P r) {π : Fin n → Fin n'} (hπ : Function.Surjective π) {l : Fin n → Pt} {l' : Fin n' → Pt} (hm : MergedPts π l l') (hl : l ∈ RS P n)
    (hd : ∀ c c', π c = π c' → ‖(l c).2.2 - (l c').2.2‖ ≤ (P.ε₀ + r) / 2) : G.g n l = G.g n' l' := by
  refine congrArg₂ (· + ·) (rho_merge G hG hπ hm hl fun c c' hc => (hd c c' hc).trans (by linarith)) (der_congr ?_)
  have h5 : ∀ᶠ r' : ℝ in nhds 0, ∀ c c', π c = π c' → ‖(adv r' l c).2.2 - (adv r' l c').2.2‖ < r := by
    refine eventually_all.2 fun c => eventually_all.2 fun c' => ?_
    by_cases hc : π c = π c'
    · filter_upwards [(adv_near hl).1 ((hd c c' hc).trans_lt (by linarith : (P.ε₀ + r) / 2 < r))] with r' hr' _ using hr'
    · exact Eventually.of_forall fun _ h => absurd h hc
  filter_upwards [h5] with r' hr'
  exact rho_merge G hG hπ (merged_adv hπ (rs_sub_os hl) hm r') (adv_mem_iff.2 hl) fun c c' hc => (hr' c c' hc).le

theorem merged_perm (π : Equiv.Perm (Fin n)) (l : Fin n → Pt) : MergedPts π (l ∘ π) l := by
  intro j
  have h : (Finset.univ.filter fun c => π c = j) = {π.symm j} := by
    ext c
    simp [Equiv.eq_symm_apply]
  rw [h]
  simp

open Classical in
/-- `ψ (g + A)`, and zero for configurations outside of the given set of energies and momenta. -/
noncomputable def GP.obs (P : CalcParam) (ψ : ℝ → ℝ) (A : ℝ) (n : ℕ) (l : Fin n → Pt) : ℝ := if l ∈ RS P n then ψ (G.g n l + A) else 0

theorem obs_eq (ψ : ℝ → ℝ) (A : ℝ) {l : Fin n → Pt} (hl : l ∈ RS P n) : G.obs P ψ A n l = ψ (G.g n l + A) := if_pos hl

/-- Functions of `g` that vanish for `g ≤ -A` belong to the class. -/
theorem obs_fv {r : ℝ} (hr : P.ε₀ < r) (hG : G.Merges P r) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (h0 : ∀ y ≤ 0, ψ y = 0) (A : ℝ) : FV P (G.obs P ψ A) := by
  obtain ⟨c₁, C, hc₁, hC, hg⟩ := g_upper G P
  let S : ℝ := (C + |A|) / c₁ + 1
  have hS : ∀ n, ∀ l ∈ RS P n, G.obs P ψ A n l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ S := fun n l hl hne c => by
    rw [obs_eq G ψ A hl] at hne
    have h1 : 0 < G.g n l + A := by
      by_contra h
      exact hne (h0 _ (not_lt.1 h))
    have h2 := hg n l hl c
    have h3 : c₁ * ‖(l c).2.2‖ ^ 2 ≤ C + |A| := by linarith [le_abs_self A]
    have h4 : ‖(l c).2.2‖ ^ 2 ≤ (C + |A|) / c₁ := by
      rw [le_div_iff₀ hc₁, mul_comm]
      exact h3
    dsimp only [S]
    nlinarith [sq_nonneg (‖(l c).2.2‖ - 1), norm_nonneg (l c).2.2]
  have hsm : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fun l => ψ (G.g n l + A)) (OS n) := fun n => hψ.comp_contDiffOn ((g_smooth G).add contDiffOn_const)
  refine fv_of (S := S) (r := (P.ε₀ + r) / 2) (by linarith) (fun n π l => ?_) (fun n => ?_) hS fun n n' π l l' hπ hm hl hd => ?_
  · by_cases hl : l ∘ π ∈ RS P n
    · have hl' : l ∈ RS P n := merged_room π.surjective hl (merged_perm π l)
      rw [obs_eq G ψ A hl, obs_eq G ψ A hl']
      rw [g_merge G hr hG π.surjective (merged_perm π l) hl fun c c' hc => ?_]
      rw [π.injective hc, sub_self, norm_zero]
      linarith [P.ε₀_pos]
    · have hl' : l ∉ RS P n := fun h => hl (by
        have h1 : MergedPts π.symm l (l ∘ π) := by
          have := merged_perm π.symm (l ∘ π)
          have e : (l ∘ π) ∘ π.symm = l := by funext c; simp
          rwa [e] at this
        exact merged_room π.symm.surjective h h1)
      rw [GP.obs, GP.obs, if_neg hl, if_neg hl']
  · have h1 : CB (G.obs P ψ A n) (BS P (S + 2) n) := (cb_bs (P := P) (hsm n) (S + 2)).congr bs_open fun l hl => obs_eq G ψ A hl.1
    let V : Set (Fin n → Pt) := RS P n ∩ ⋃ c, {l : Fin n → Pt | S + 1 < ‖(l c).2.2‖}
    have hV : IsOpen V := rs_open.inter (isOpen_iUnion fun c => isOpen_lt (by fun_prop) (by fun_prop))
    have h2 : CB (G.obs P ψ A n) V := (cb_const (0 : ℝ) V).congr hV fun l hl => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 hl.2
      by_contra hne
      have h3 := hS n l hl.1 hne c
      have h4 : S + 1 < ‖(l c).2.2‖ := hc
      linarith
    refine (CB.union bs_open hV h1 h2).mono fun l hl => ?_
    by_cases hb : ∀ c, ‖(l c).2.2‖ < S + 2
    · exact Or.inl ⟨hl, hb⟩
    · push Not at hb
      obtain ⟨c, hc⟩ := hb
      exact Or.inr ⟨hl, mem_iUnion.2 ⟨c, by change S + 1 < _; linarith⟩⟩
  · rw [obs_eq G ψ A hl, obs_eq G ψ A (merged_room hπ hl hm), g_merge G hr hG hπ hm hl hd]

/-- The derivative of `ψ (g + A)`. -/
theorem obs_der {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (A : ℝ) {l : Fin n → Pt} (hl : l ∈ RS P n) : der (G.obs P ψ A n) l = deriv ψ (G.g n l + A) * G.Q n l := by
  have hos := rs_sub_os hl
  have h1 : (fun r : ℝ => G.obs P ψ A n (adv r l)) = fun r => ψ (G.g n (adv r l) + A) := funext fun r => obs_eq G ψ A (adv_mem_iff.2 hl)
  have h2 : HasDerivAt (fun r : ℝ => G.g n (adv r l)) (G.Q n l) 0 := by
    rw [← der_g G hos]
    exact ((line_smooth (g_smooth G) hos).contDiffAt.differentiableAt (by simp)).hasDerivAt
  have h3 : HasDerivAt ψ (deriv ψ (G.g n l + A)) (G.g n (adv 0 l) + A) := by
    rw [adv_zero]
    exact (hψ.contDiffAt.differentiableAt (by simp)).hasDerivAt
  rw [der, h1]
  exact (h3.comp (0 : ℝ) (h2.add_const A)).deriv

/-- **The increasing function**: its derivative is at least `∂² ρ` for velocities at most `K₁`. -/
theorem obs_of {r : ℝ} (hr : P.ε₀ < r) (hG : G.Merges P r) (K₁ : ℝ) : ∃ f : ∀ n, (Fin n → Pt) → ℝ, Obs P f ∧ ∀ n, ∀ l ∈ RS P n, (∀ c, ‖(l c).2.2‖ ≤ K₁) → G.Q n l ≤ der (f n) l := by
  obtain ⟨C, hC, hg⟩ := g_bdd G P K₁
  refine ⟨G.obs P ramp (C + 1), ⟨obs_fv G hr hG ramp_smooth (fun y hy => ramp_zero hy) _, fun n l hl => ?_⟩, fun n l hl hK => ?_⟩
  · rw [obs_der G ramp_smooth _ hl]
    exact mul_nonneg (ramp_deriv _).1 (Q_nonneg G (rs_sub_os hl))
  · rw [obs_der G ramp_smooth _ hl]
    have h1 := (abs_le.1 (hg n l hl hK)).1
    exact le_mul_of_one_le_left (Q_nonneg G (rs_sub_os hl)) ((ramp_deriv _).2 (by linarith))

/-- **Cutoffs.** -/
theorem cutOK_of {r : ℝ} (hr : P.ε₀ < r) (hG : G.Merges P r) : CutOK P := by
  intro K₁
  obtain ⟨C, hC, hg⟩ := g_bdd G P K₁
  refine ⟨G.obs P Real.smoothTransition (C + 1), obs_fv G hr hG Real.smoothTransition.contDiff (fun y hy => Real.smoothTransition.zero_of_nonpos hy) _, fun n l hl => ?_, fun n l hl hK => ?_⟩
  · rw [obs_eq G _ _ hl]
    exact Real.smoothTransition.nonneg _
  · rw [obs_eq G _ _ hl]
    have h1 := (abs_le.1 (hg n l hl hK)).1
    exact (Real.smoothTransition.one_of_one_le (by linarith)).ge

end

end IsingCompleteness.Vel
