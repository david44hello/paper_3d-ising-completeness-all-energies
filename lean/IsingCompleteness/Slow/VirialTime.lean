-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.VirialEnd

/-!
# The virial estimate for one large time

`Setup` holds all facts for one time `t`. The three functions of the time `s ∈ [0, t]` are `aF`, the sum `A`, `qF`, the kinetic energy, and `yF`, the distances of the clusters.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Virial

section
variable {Z : Cut} {P : CalcParam} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {𝒞 : Calculus Em P}

/-- The functions of the virial estimate, for all scales. -/
structure FunsAll (P : CalcParam) (Z : Cut) (K : ℕ → ℝ) (s c₅ C₁ L₁ : ℝ) : Prop where
  c₅_pos : 0 < c₅
  c₅_le : c₅ ≤ 1 / 2
  C₁_nn : 0 ≤ C₁
  L₁_one : 1 ≤ L₁
  K_one : 1 ≤ K 0
  psi : ∀ M r : ℝ, L₁ ≤ M → M ≤ r → RF P.m P.Y K s M M (psi Z M r) ∧ RF P.m P.Y K s M M fun n l => psi Z M r n (fl 1 l)
  del : ∀ M₁ M r : ℝ, 1 ≤ M₁ → M₁ ≤ M → L₁ ≤ M → M ≤ r → RF P.m P.Y K s M₁ 1 (del Z M r)
  wts : ∀ L r : ℝ, 0 < L → L ≤ r → RF P.m P.Y K s L 1 (fun _ l => Z.spread r l) ∧ RF P.m P.Y K s L 1 (fun _ l => Z.kin r l)
  low : ∀ L r : ℝ, L₁ ≤ L → L ≤ c₅ * r → RF P.m P.Y K s L 1 (low Z c₅ C₁ L r) ∧ ∀ n l, Adm P.m P.Y l → 0 ≤ low Z c₅ C₁ L r n l
  top : ∀ M r : ℝ, r / 2 ≤ M → M ≤ r → L₁ ≤ c₅ * r → RF P.m P.Y K s (c₅ * r) 1 (top Z c₅ C₁ M r) ∧ ∀ n l, Adm P.m P.Y l → 0 ≤ top Z c₅ C₁ M r n l

/-- All facts for one large time. -/
structure Setup (𝒞 : Calculus Em P) (Z : Cut) (K : ℕ → ℝ) (s C₃ D L Df Dg Dop D' ρ t eps : ℝ) (N : ℕ) (X : ℝ) (B : Reg Idx.one) (r c₅ C₁ : ℝ) (n n₁ : ℕ) (u : T.Fam Idx.one) : Prop where
  env : Env 𝒞 Z K s C₃ D L Df Dg Dop D' ρ (nextScale L X) t eps N X B
  funs : Funs P Z K s L r c₅ C₁ n
  lam0 : 0 < nextScale L X
  r0 : 0 < r
  eq₁ : 2 ^ n₁ * L = nextScale L X
  le₁ : n₁ ≤ n
  len : 2 ^ n * L ≤ r
  ler : r ≤ t
  lamr : nextScale L X ≤ c₅ * r
  c₅n : c₅ * r ≤ 2 ^ n * L
  exp : r ≤ Real.exp (nextScale L X ^ (1 / 40 : ℝ))
  lt : L < nextScale L X
  near : ∀ x : ℝ, 0 ≤ x → x ≤ t + 1 → ∃ w, NearS Em P L ρ (nextScale L X) t eps X B (T.evolF Idx.one x u) w

theorem exists_setup {K : ℕ → ℝ} {s C₃ D r' Df Dop D' L₀ L₁ L Dg Lg ε c₅ C₁ ρ t Q ℓ : ℝ} {u : T.Fam Idx.one} (hc : Const 𝒞 Z K s C₃ D r' Df Dop D' L₀) (hf : FunsAll P Z K s c₅ C₁ L₁) (hL₀ : L₀ ≤ L) (hL₁ : L₁ ≤ L) (hDg : 0 ≤ Dg) (hLg : 1 ≤ Lg)
    (hg : FormBounds 𝒞 K s ρ Dg Lg) (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (htl : Large L P.δ ε c₅ ρ (Lg + L + 1) Q ℓ t)
    (hu : ∀ x : ℝ, 0 ≤ x → x ≤ t + 1 → ∃ u'' : T.Fam Idx.one, IsState Em ρ t (P.Y / 4) 2 (ballReg (2 * t ^ (1 + P.δ))) u'' ∧ ‖T.evolF Idx.one x u - u''‖ ≤ Real.exp (-(t ^ (P.δ / 5)))) :
    ∃ n n₁ : ℕ, Setup 𝒞 Z K s C₃ D L Df Dg Dop D' ρ t (Real.exp (-(t ^ (P.δ / 5)))) (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) (ballReg (4 * t ^ (1 + P.δ))) (ε * t) c₅ C₁ n n₁ u := by
  have hL1 : 1 ≤ L := hf.L₁_one.trans hL₁
  have hL0 : 0 < L := by linarith
  have ht1 := htl.one
  have ht0 : 0 < t := by linarith
  have hlamR := htl.lamR
  have hlamr := htl.lamr
  have hlamt := htl.lamt
  have hquart := htl.quarter
  have hrate := htl.rate
  have hexp := htl.exp
  have he0 : 0 ≤ Real.exp (-(t ^ (P.δ / 5))) := (Real.exp_pos _).le
  generalize heps : Real.exp (-(t ^ (P.δ / 5))) = eps at *
  have hpow : 0 ≤ t ^ (1 + P.δ) := by positivity
  have hsub : ∀ w, ballReg (2 * t ^ (1 + P.δ)) w ⊆ ballReg (4 * t ^ (1 + P.δ)) w := fun w x hx => by
    have h1 : dist x.2 0 ≤ 2 * t ^ (1 + P.δ) := hx
    change dist x.2 0 ≤ 4 * t ^ (1 + P.δ)
    linarith
  have hball : Ball (4 * t ^ (1 + P.δ)) (ballReg (4 * t ^ (1 + P.δ))) := fun w => ⟨fun _ => 0, fun x hx => hx⟩
  generalize 4 * t ^ (1 + P.δ) = X at *
  have het : eps ≤ t * eps := le_mul_of_one_le_left he0 ht1
  have hr0 : 0 < ε * t := by positivity
  have hrt : ε * t ≤ t := mul_le_of_le_one_left ht0.le hε1.le
  generalize ε * t = r at *
  have hLlam : L < nextScale L X := by linarith
  have hlam0 : 0 < nextScale L X := by linarith
  have hN : nextScale L X ≤ 2 ^ (⌈t⌉₊ + 1) * L := by
    have h1 : (⌈t⌉₊ : ℝ) ≤ 2 ^ ⌈t⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self (n := ⌈t⌉₊)).le
    have h2 : (2 : ℝ) ^ (⌈t⌉₊ + 1) = 2 ^ ⌈t⌉₊ * 2 := pow_succ _ _
    have h3 := Nat.le_ceil t
    have h4 : (0 : ℝ) < 2 ^ ⌈t⌉₊ := by positivity
    have h5 : (2 : ℝ) ^ (⌈t⌉₊ + 1) ≤ 2 ^ (⌈t⌉₊ + 1) * L := le_mul_of_one_le_right (by positivity) hL1
    linarith
  have env := env_of (t := t) (B := ballReg X) hc hL₀ hDg hg (show Lg ≤ nextScale L X by linarith) hN he0 (het.trans hquart) hball
  obtain ⟨n₁, hn₁, -, -⟩ := nextScale_spec hL1 X
  have hc₅ := hf.c₅_pos
  have hc₅r : c₅ * r ≤ r / 2 := by nlinarith [hf.c₅_le]
  have hLcr : L ≤ c₅ * r := hLlam.le.trans hlamr
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := r / L) (y := 2) (by rw [one_le_div hL0]; linarith) one_lt_two
  rw [le_div_iff₀ hL0] at hn1
  rw [div_lt_iff₀ hL0, pow_succ] at hn2
  have hrn : r / 2 ≤ 2 ^ n * L := by linarith
  have hnn : n₁ ≤ n := by
    have h1 : (2 : ℝ) ^ n₁ * L < 2 ^ (n + 1) * L := by rw [← hn₁, pow_succ]; linarith
    have := (dyadic_lt hL1).1 h1
    omega
  have mono : ∀ {i j : ℕ}, i ≤ j → (2 : ℝ) ^ i * L ≤ 2 ^ j * L := fun hij => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hij) hL0.le
  have hLk : ∀ k : ℕ, L ≤ 2 ^ k * L := env.L_le
  exact ⟨n, n₁,
    { env := env
      funs :=
        { c₅_pos := hc₅
          C₁_nn := hf.C₁_nn
          K_nn := (hf.wts 1 1 one_pos le_rfl).1.nn
          K_one := hf.K_one
          psi := fun k hk => hf.psi _ r (hL₁.trans (hLk k)) ((mono hk.le).trans hn1)
          del := fun M₁ k hk h1 h2 => hf.del M₁ _ r h1 h2 (hL₁.trans (hLk k)) ((mono hk).trans hn1)
          spread := fun M hM hMr => (hf.wts M _ hM hMr).1
          kin := (hf.wts L L hL0 le_rfl).2
          low := hf.low L r hL₁ hLcr
          top := hf.top _ r hrn hn1 (hL₁.trans hLcr) }
      lam0 := hlam0
      r0 := hr0
      eq₁ := hn₁.symm
      le₁ := hnn
      len := hn1
      ler := hrt
      lamr := hlamr
      c₅n := hc₅r.trans hrn
      exp := hrt.trans hexp
      lt := hLlam
      near := fun x hx0 hx1 => by
        obtain ⟨w, hw, hw'⟩ := hu x hx0 hx1
        exact ⟨w, nearS_of hρ hL1 env.G_one env.G_two hw hsub hrate hw'⟩ }⟩

/-- The sum `A` as a function of the time. -/
noncomputable def aF (𝒞 : Calculus Em P) (Z : Cut) (C₃ L : ℝ) (N : ℕ) (X : ℝ) (B : Reg Idx.one) (r : ℝ) (n : ℕ) (u : T.Fam Idx.one) (x : ℝ) : ℝ := Asum 𝒞 Z C₃ L N X B r n (T.evolF Idx.one x u)

/-- The kinetic energy of the clusters as a function of the time. -/
noncomputable def qF (𝒞 : Calculus Em P) (Z : Cut) (C₃ L : ℝ) (N : ℕ) (X : ℝ) (B : Reg Idx.one) (u : T.Fam Idx.one) (x : ℝ) : ℝ := vl 𝒞 Z C₃ L N X B 0 (fun _ l => Z.kin L l) (T.evolF Idx.one x u)

/-- The distances of the clusters as a function of the time. -/
noncomputable def yF (𝒞 : Calculus Em P) (Z : Cut) (B : Reg Idx.one) (R : ℝ) (u : T.Fam Idx.one) (x : ℝ) : ℝ := qf 𝒞 R B (fun _ l => Z.spread R l) (T.evolF Idx.one x u)

theorem aF_continuous (C₃ L : ℝ) (N : ℕ) (X : ℝ) (B : Reg Idx.one) (r : ℝ) (n : ℕ) (u : T.Fam Idx.one) : Continuous (aF 𝒞 Z C₃ L N X B r n u) := by
  unfold aF Asum
  refine continuous_finsetSum _ fun k _ => ?_
  unfold vl valT
  exact qf_continuous _ _ _ _ (evolF_continuous u)

theorem qF_continuous (C₃ L : ℝ) (N : ℕ) (X : ℝ) (B : Reg Idx.one) (u : T.Fam Idx.one) : Continuous (qF 𝒞 Z C₃ L N X B u) := qf_continuous _ _ _ _ (evolF_continuous u)

theorem yF_continuous (B : Reg Idx.one) (R : ℝ) (u : T.Fam Idx.one) : Continuous (yF 𝒞 Z B R u) := qf_continuous _ _ _ (ContinuousLinearMap.id ℂ _) (evolF_continuous u)

section
variable {K : ℕ → ℝ} {s C₃ D L Df Dg Dop D' ρ t eps X r c₅ C₁ ℓ : ℝ} {N n n₁ : ℕ} {B : Reg Idx.one} {u : T.Fam Idx.one}

/-- The constant of the errors. -/
noncomputable def Ce (Df Dop D D' C₁ : ℝ) : ℝ := (2 + C₁) * (Df * (1 + 8 * D) + D' * (1 + 4 * D)) * (1 - (2 : ℝ) ^ (-(1 / 2) : ℝ))⁻¹ + 25 * Dop * C₁ + Df * (1 + 4 * D) + 1

theorem Setup.errors (h : Setup 𝒞 Z K s C₃ D L Df Dg Dop D' ρ t eps N X B r c₅ C₁ n n₁ u) (hδ1 : P.δ ≤ 1) (het : eps ≤ t * eps)
    (hQ : Qc (6 * Df + 3 * Dg + 2 * D') (1 - (2 : ℝ) ^ (-(1 / 4) : ℝ))⁻¹ C₁ Df Dg * (nextScale L X ^ (-(1 / 4) : ℝ) + nextScale L X ^ (-(P.δ / 2)) + 1 / nextScale L X + t * eps) ≤ L ^ (-(P.δ / 2))) :
    (2 + C₁) * ∑ k ∈ Finset.range n, err (Df * (1 + 8 * D) + D' * (1 + 4 * D)) (6 * Df + 3 * Dg + 2 * D') L (nextScale L X) eps k + 25 * Dop * (C₁ / L) + Df * (L ^ (-(P.δ / 2)) + (2 * eps + 4 * D / L ^ 3)) + C₁ * (Dg * (1 / nextScale L X + eps)) +
      Dg * (1 / nextScale L X + eps) + Dg * (nextScale L X ^ (-(P.δ / 2)) + eps) ≤ Ce Df Dop D D' C₁ * L ^ (-(P.δ / 2)) ∧ Dg * (nextScale L X ^ (-(P.δ / 2)) + eps) ≤ L ^ (-(P.δ / 2)) / 4 := by
  have hD := h.env.D_nn
  have hDf := h.env.Df_nn
  have hDg := h.env.Dg_nn
  have hD' := h.env.D'_nn
  have hL1 := h.env.L_one
  have hL0 : 0 < L := by linarith
  have hlam0 := h.lam0
  have hδ := P.δ_pos
  have hS₁ : 0 ≤ (1 - (2 : ℝ) ^ (-(1 / 2) : ℝ))⁻¹ := inv_nonneg.2 (by linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)])
  have hS₂ : 0 ≤ (1 - (2 : ℝ) ^ (-(1 / 4) : ℝ))⁻¹ := inv_nonneg.2 (by linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two (show (-(1 / 4) : ℝ) ≤ 0 by norm_num)])
  have hU : 0 ≤ Df * (1 + 8 * D) + D' * (1 + 4 * D) := by positivity
  have hH : 0 ≤ 6 * Df + 3 * Dg + 2 * D' := by positivity
  have hsum := sum_err hU hH hL1 hlam0 h.env.eps_nn (h.len.trans h.ler)
  have e1 : L ^ (-(1 / 2) : ℝ) ≤ L ^ (-(P.δ / 2)) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have e2 : 1 / L ≤ L ^ (-(P.δ / 2)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have e3 : 1 / L ^ 3 ≤ L ^ (-(P.δ / 2)) := (one_div_le_one_div_of_le hL0 (le_self_pow₀ hL1 (by norm_num))).trans e2
  have r1 : C₁ / L = C₁ * (1 / L) := by ring
  have r2 : 4 * D / L ^ 3 = 4 * D * (1 / L ^ 3) := by ring
  rw [r1, r2]
  exact total_err hU hH hS₁ hS₂ h.env.Dop_nn hDf hDg hD h.funs.C₁_nn e1 e2 e3 (Real.rpow_nonneg hlam0.le _) (Real.rpow_nonneg hlam0.le _) (one_div_nonneg.2 hlam0.le) h.env.eps_nn het hsum hQ

theorem Setup.step (h : Setup 𝒞 Z K s C₃ D L Df Dg Dop D' ρ t eps N X B r c₅ C₁ n n₁ u) {E : ℝ}
    (hE : (2 + C₁) * ∑ k ∈ Finset.range n, err (Df * (1 + 8 * D) + D' * (1 + 4 * D)) (6 * Df + 3 * Dg + 2 * D') L (nextScale L X) eps k + 25 * Dop * (C₁ / L) + Df * (L ^ (-(P.δ / 2)) + (2 * eps + 4 * D / L ^ 3)) + C₁ * (Dg * (1 / nextScale L X + eps)) +
      Dg * (1 / nextScale L X + eps) + Dg * (nextScale L X ^ (-(P.δ / 2)) + eps) ≤ E) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ t) :
    2 * qF 𝒞 Z C₃ L N X B u x - 2 * C₁ * yF 𝒞 Z B (c₅ * r) u x - E ≤ aF 𝒞 Z C₃ L N X B r n u (x + 1) - aF 𝒞 Z C₃ L N X B r n u x := by
  obtain ⟨w, hw⟩ := h.near x hx0 (by linarith)
  obtain ⟨w', hw'⟩ := h.near (x + 1) (by linarith) (by linarith)
  have hev : T.evolF Idx.one (x + 1) u = T.evolF Idx.one 1 (T.evolF Idx.one x u) := by rw [add_comm, evolF_add]
  have he : ‖w' - T.evolF Idx.one 1 w‖ ≤ 2 * eps := by
    have h1 : w' - T.evolF Idx.one 1 w = -(T.evolF Idx.one (x + 1) u - w') + T.evolF Idx.one 1 (T.evolF Idx.one x u - w) := by rw [map_sub, ← hev]; abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, evolF_norm]
    linarith [hw.near, hw'.near]
  have key := one_step h.env h.lam0 h.funs hw hw' he h.eq₁ h.le₁ h.len h.ler h.lamr h.c₅n h.exp h.lt
  unfold qF yF aF
  exact le_trans (sub_le_sub_left hE _) key

theorem Setup.bound (h : Setup 𝒞 Z K s C₃ D L Df Dg Dop D' ρ t eps N X B r c₅ C₁ n n₁ u) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ t + 1) : |aF 𝒞 Z C₃ L N X B r n u x| ≤ 25 * Dop * r := by
  obtain ⟨w, hw⟩ := h.near x hx0 hx1
  have hL1 := h.env.L_one
  have hDop := h.env.Dop_nn
  unfold aF Asum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ k ∈ Finset.range n, 25 * Dop * (2 ^ k * L) := Finset.sum_le_sum fun k hk => by
        have hk' := Finset.mem_range.1 hk
        have h1 : (2 : ℝ) ^ k * L ≤ 2 ^ n * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk'.le) (by linarith)
        exact h.env.bound hw (h1.trans (h.len.trans h.ler)) (h.funs.psi k hk').1
    _ = 25 * Dop * ∑ k ∈ Finset.range n, 2 ^ k * L := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((sum_dyadic_le hL1 n).trans h.len) (by positivity)

theorem Setup.low (h : Setup 𝒞 Z K s C₃ D L Df Dg Dop D' ρ t eps N X B r c₅ C₁ n n₁ u) (hE : Dg * (nextScale L X ^ (-(P.δ / 2)) + eps) ≤ ℓ / 4) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ t) : -(ℓ / 4) ≤ yF 𝒞 Z B (c₅ * r) u x := by
  obtain ⟨w, hw⟩ := h.near x hx0 (by linarith)
  have hcr0 : 0 < c₅ * r := h.lam0.trans_le h.lamr
  have hDg := h.env.Dg_nn
  have h1 := h.env.fb2.nonneg (c₅ * r) h.lamr _ B (T.evolF Idx.one x u) 1 eps _ (h.funs.spread _ hcr0 le_rfl) (fun n l _ => by unfold Cut.spread; linarith [one_le_one (Z := Z) hcr0 l]) (h.env.scell' h.lamr (h.lt.le.trans h.lamr)).1 h.env.eps_one
    ⟨w, hw.st _ h.lamr (h.c₅n.trans (h.len.trans h.ler)), hw.near⟩
  rw [mul_one] at h1
  have h2 : (c₅ * r) ^ (-(P.δ / 2)) ≤ nextScale L X ^ (-(P.δ / 2)) := Real.rpow_le_rpow_of_nonpos h.lam0 h.lamr (by linarith [P.δ_pos])
  have h3 : Dg * ((c₅ * r) ^ (-(P.δ / 2)) + eps) ≤ Dg * (nextScale L X ^ (-(P.δ / 2)) + eps) := by gcongr
  unfold yF
  linarith

/-- The mean values over the time `[0, t]`. -/
theorem Setup.mean (h : Setup 𝒞 Z K s C₃ D L Df Dg Dop D' ρ t eps N X B r c₅ C₁ n n₁ u) {ε Cₑ : ℝ} (hε : 0 ≤ ε) (hr : r = ε * t) (ht0 : 0 < t) (hC : 0 ≤ Cₑ) (hℓ : 0 ≤ ℓ)
    (h1 : ∀ x, 0 ≤ x → x ≤ t → 2 * qF 𝒞 Z C₃ L N X B u x - 2 * C₁ * yF 𝒞 Z B (c₅ * r) u x - Cₑ * ℓ ≤ aF 𝒞 Z C₃ L N X B r n u (x + 1) - aF 𝒞 Z C₃ L N X B r n u x) (h2 : ∀ x, 0 ≤ x → x ≤ t → -(ℓ / 4) ≤ yF 𝒞 Z B (c₅ * r) u x) :
    (1 / t) * ∫ x in (0 : ℝ)..t, qF 𝒞 Z C₃ L N X B u x ≤ 2 * (25 * Dop + Cₑ + C₁) * (ε + ℓ + (1 / t) * ∫ x in (0 : ℝ)..t, yF 𝒞 Z B (c₅ * r) u x) := by
  have hy := yF_continuous (𝒞 := 𝒞) (Z := Z) B (c₅ * r) u
  have hint := integral_step (aF_continuous C₃ L N X B r n u) (qF_continuous C₃ L N X B u) hy ht0.le h1 h.bound
  have hyint : -(ℓ / 4) * t ≤ ∫ x in (0 : ℝ)..t, yF 𝒞 Z B (c₅ * r) u x := by
    have h3 := intervalIntegral.integral_mono_on ht0.le (continuous_const.intervalIntegrable (μ := volume) (0 : ℝ) t) (hy.intervalIntegrable 0 t) fun x hx => h2 x hx.1 hx.2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h3
    linarith
  generalize ∫ x in (0 : ℝ)..t, yF 𝒞 Z B (c₅ * r) u x = Iy at *
  generalize ∫ x in (0 : ℝ)..t, qF 𝒞 Z C₃ L N X B u x = Iq at *
  have hDop := h.env.Dop_nn
  refine final_arith (by positivity) hC h.funs.C₁_nn hε hℓ ?_ ?_
  · rw [one_div, ← div_eq_inv_mul, le_div_iff₀ ht0]
    exact hyint
  · have h3 : 2 * (1 / t * Iq) = (1 / t) * (2 * Iq) := by ring
    have h4 : 2 * C₁ * (1 / t * Iy) + Cₑ * ℓ + 2 * (25 * Dop) * ε = (1 / t) * (2 * C₁ * Iy + Cₑ * ℓ * t + 2 * (25 * Dop * r)) := by
      rw [hr]
      field_simp
    rw [h3, h4]
    exact mul_le_mul_of_nonneg_left hint (by positivity)

end

/-- The values of the statement are the functions `qF` and `yF`. -/
theorem value_kin (C₃ L t : ℝ) (B : Reg Idx.one) (u : T.Fam Idx.one) (x : ℝ) :
    (𝒞.value Z C₃ (scalesAt P C₃ L t) L (fun _ l => (Z.kin L l : ℂ)) Idx.one B (T.evolF Idx.one x u)).re = qF 𝒞 Z C₃ L (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) B u x := by
  have h1 : ∀ M, M = L → vl 𝒞 Z C₃ L (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) B 0 (fun _ l => Z.kin L l) (T.evolF Idx.one x u) = valT 𝒞 M (tw 𝒞 Z C₃ L M (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) B) (fun _ l => Z.kin L l) (T.evolF Idx.one x u) := by
    rintro M rfl
    unfold vl
    rw [pow_zero, one_mul]
  unfold qF
  rw [h1 L rfl]
  unfold tw
  rw [scalesM_self]
  rfl

end

end Virial

end IsingCompleteness
