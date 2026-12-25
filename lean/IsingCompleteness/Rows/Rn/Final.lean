-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Final
public import IsingCompleteness.Rows.Rn.Pattern
public import IsingCompleteness.Rows.Rn.Prob
public import IsingCompleteness.Rows.Rn.Relabel

/-!
# Finite readings for all systems of at most `nκ` copies: the choice of the parameters

This is `Readings/Final.lean` for several copies. All numbers are chosen before the system of copies, so one reading serves all systems.
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory Filter

/-- The bound that the readings satisfy in the system `γ` of copies with the height functions `δ`. -/
def ServesSystem (S : ScalingSequence) {ι : Type} (F : ι → Set Vec3) (u : ℝ) (a : ℕ) (ε : ℝ) {r q : ℕ} (c : Fin r → ι) (lo hi : Fin r → Vec3)
    (var : Fin r → NNReal) (bin : (Fin r → ℝ) → Fin q) (k : ℕ) (κ : Type) [Fintype κ] (γ : ι → κ) (δ : κ → Vec3 → ℝ) : Prop :=
  Heights F γ δ u a → ∀ Nn Out : κ → Set Vec3, (∀ j, ∀ x ∈ Nn j, 8 * u < δ j x) → (∀ j, ∀ x ∈ Out j, δ j x < -(8 * u)) →
    ∀ f g : (κ → Spins) → ℝ, Measurable[copyAlg {z | z.2 ∈ sitesIn S k (Nn z.1)}] f → Measurable[copyAlg {z | z.2 ∈ sitesIn S k (Out z.1)}] g →
      Integrable g (S.lawN κ k) →
        |defectG (S.lawN κ k) (probN (fun l => γ (c l)) lo hi var bin S k) f g| ≤ ε * (∫ σ, |f σ| ∂(S.lawN κ k)) * ∫ σ, |g σ| ∂(S.lawN κ k)

open Classical in
/-- The patches in all copies. -/
noncomputable def patchAll {κ : Type} [Fintype κ] (δ : κ → Vec3 → ℝ) (a M : ℕ) : Finset (κ × Site) :=
  (Finset.univ ×ˢ cube (a * M)).filter fun z => z.2 ∈ patchSetN (δ z.1) a M

theorem mem_patchAll {κ : Type} [Fintype κ] {δ : κ → Vec3 → ℝ} {a M : ℕ} {z : κ × Site} :
    z ∈ patchAll δ a M ↔ z.2 ∈ patchSetN (δ z.1) a M := by
  classical
  simp only [patchAll, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨(mem_patchSetN.1 h).1, h⟩⟩

theorem patchAll_card {κ : Type} [Fintype κ] (δ : κ → Vec3 → ℝ) {a M : ℕ} (hM : 1 ≤ M) :
    ((patchAll δ a M).card : ℝ) ≤ Fintype.card κ * ((2 * a + 1) * M) ^ 3 := by
  classical
  have h3 : (patchAll δ a M).card ≤ ((Finset.univ : Finset κ) ×ˢ cube (a * M)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Finset.card_product, card_cube, Finset.card_univ] at h3
  have h4 : ((patchAll δ a M).card : ℝ) ≤ Fintype.card κ * (2 * (a * M) + 1) ^ 3 := by exact_mod_cast h3
  have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 3) (Nat.cast_nonneg _))
  linarith

set_option maxHeartbeats 3200000 in
/-- **Finite readings for all systems of at most `nκ` copies.** -/
theorem readings_mainN {S : ScalingSequence} (hScr : ScreeningInputs S) {ι : Type} [Fintype ι] (F : ι → Set Vec3) (u : ℝ) (hu : 0 < u)
    (a nκ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (r q : ℕ) (c : Fin r → ι) (lo hi : Fin r → Vec3) (var : Fin r → NNReal) (bin : (Fin r → ℝ) → Fin q),
      (∀ l, 0 < var l) ∧ (∀ l l', l ≠ l' → c l = c l' → Disjoint (box (lo l) (hi l)) (box (lo l') (hi l'))) ∧ Measurable bin ∧
      (∀ l, box (lo l) (hi l) ⊆ Metric.cthickening (4 * u) (F (c l))) ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (κ : Type) [Fintype κ], Fintype.card κ ≤ nκ → ∀ (γ : ι → κ) (δ : κ → Vec3 → ℝ),
        ServesSystem S F u a ε c lo hi var bin k κ γ δ := by
  classical
  obtain ⟨⟨μc, pm, pp, hc, hCS, hMS, hOsc, hMK⟩, hodds⟩ := hScr
  set n₁ : ℝ := (nκ : ℝ) + 1 with hn₁
  have hn₁1 : 1 ≤ n₁ := by rw [hn₁]; linarith [(Nat.cast_nonneg nκ : (0 : ℝ) ≤ nκ)]
  have hn₁0 : 0 < n₁ := by linarith
  -- the conditional odds
  obtain ⟨K₀, hK₀⟩ := hodds (2 * u) (2 * a) (by positivity)
  set K : ℝ := nκ * (max K₀ 0 + 1) with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (by have := le_max_right K₀ 0; linarith)
  set E : ℝ := Real.exp K with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the oscillation after observations
  obtain ⟨δ₄, C₄, β₀, hδ₄, hβ₀, hosc⟩ := hOsc 4 (by norm_num)
  obtain ⟨cs, k₁, hcs, hstab⟩ := hMS.2 δ₄ hδ₄
  set c₁ : ℝ := min (cs / 2) (u / 2) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  obtain ⟨M, hM3, hMX, hMε⟩ := patch_numbers E C₄ c₁ (ε / 2 / n₁) a hE0 hc₁0 (by positivity) (max (6 / c₁) (4 / u))
  have hM0 : (0 : ℝ) < M := by have : (3 : ℝ) ≤ M := by exact_mod_cast hM3
                               linarith
  -- the precision
  obtain ⟨c₂, hc₂, k₂, hprec⟩ := precision_ge S hc hCS hMS
  set t : ℝ := c₂ * (M : ℝ) ^ 3 with ht_def
  have ht : 0 < t := by positivity
  -- the moments
  obtain ⟨Am₁, k₃, hmom⟩ := moments_le S hc hCS hMS hMK a t ht.le
  set Am : ℝ := n₁ ^ 3 * |Am₁| with hAm
  obtain ⟨η, ε₁, hη, hε₁, hηε⟩ := bin_numbers Am E (ε / 2) hE0 (by positivity)
  set η' : ℝ := η / n₁ ^ 3 with hη'
  have hη'0 : 0 < η' := by positivity
  -- the kernel
  obtain ⟨C₀, hC₀, k₄, hkap⟩ := kap_le S hc hCS hMS
  obtain ⟨B, hB0, hBsq, hBtail⟩ := kernel_sums C₀ pp hC₀ (hCS.1.trans hCS.2.1) hCS.2.2.1 a
  obtain ⟨s, η₁, hs0, hs, hη₁, hgrid⟩ := grid_numbers t η' (Fintype.card ι * B) u a hη'0 (mul_nonneg (Nat.cast_nonneg _) hB0) hu
  obtain ⟨H, hH, hHtail⟩ := hBtail η₁ hη₁
  obtain ⟨m, hm1, hmu, hmη⟩ := hgrid H
  -- the bins
  obtain ⟨q, bin, -, hbin, -, hgood⟩ := exists_bins (shellN F u a m).card (2 * Real.exp (2 * (2 ^ 2 * Am))) ε₁ hε₁
  -- the scale
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (max (m : ℝ) (3 * M)) (max (2 / u) (2 / c₁)))
  obtain ⟨k₅, hk₅⟩ := eventually_atTop.1 (R_tendsto S hc hCS hMS N₀)
  obtain ⟨k₆, hk₆⟩ := eventually_atTop.1 (S.β_tendsto.eventually (lt_mem_nhds hβ₀))
  have hvar := noiseVar_coe hm1 hs ht
  refine ⟨(shellN F u a m).card, q, fun l => (numN (shellN F u a m) l).1, fun l => gridLo m s (boxSite F u a m l),
    fun l => gridHi m s (boxSite F u a m l), fun _ => noiseVar m s t, fun y => bin fun c => (Real.sqrt (noiseVar m s t))⁻¹ * y c,
    fun _ => by rw [← NNReal.coe_pos, hvar.1]; exact hvar.2,
    fun l l' h h' => grid_disjoint hm1 hs0 fun h2 => h (numN_inj _ (Prod.ext h' h2)),
    hbin.comp (measurable_pi_iff.2 fun c => measurable_const.mul (measurable_pi_apply c)),
    fun l x hx => (mem_shellN.1 (numN_mem _ l)).2 ⟨(grid_le hs0.le _).1.trans hx.1, hx.2.trans (grid_le hs0.le _).2⟩,
    k₁ + k₂ + k₃ + k₄ + k₅ + k₆, ?_⟩
  intro k hk κ _ hκ γ δ hδ Nn Out hNn hOut f g hf hg hgi
  have hκ1 : (Fintype.card κ : ℝ) ≤ nκ := by exact_mod_cast hκ
  have hκ2 : (Fintype.card κ : ℝ) + 1 ≤ n₁ := by rw [hn₁]; linarith
  have hκ0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hκ3 : ((Fintype.card κ : ℝ) + 1) ^ 3 ≤ n₁ ^ 3 := pow_le_pow_left₀ (by linarith) hκ2 3
  -- the numbers at the scale `R`
  set R := S.R k with hR_def
  have hRN : (N₀ : ℝ) ≤ R := by exact_mod_cast hk₅ k (by omega)
  have hRb := hN₀.trans hRN
  have hRm : (m : ℝ) ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hRb
  have hRM : 3 * (M : ℝ) ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hRb
  have hRu : 2 / u ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hRb
  have hRc : 2 / c₁ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hRb
  have hM3' : (3 : ℝ) ≤ M := by exact_mod_cast hM3
  have hR0 : (0 : ℝ) < R := by linarith
  have hmR : m ≤ R := by exact_mod_cast hRm
  have hR1 : 1 ≤ R := hm1.trans hmR
  have hRu' : 1 / (R : ℝ) ≤ u / 2 := by
    rw [div_le_div_iff₀ hR0 two_pos, one_mul]; rwa [div_le_iff₀ hu, mul_comm] at hRu
  have hRc' : 2 ≤ c₁ * R := by rwa [div_le_iff₀ hc₁0, mul_comm] at hRc
  have g₀ : GridN F γ δ u a m R s := ⟨hδ, hu, hm1, hmR, hs0, hs, by linarith⟩
  have hβk := S.β_mem k
  have hμk := S.bulk k
  haveI := hμk.1
  let A₀ : κ → Finset Site := fun j => (cube (a * R)).filter fun x => 8 * u < δ j (pos R x)
  let I₀ : κ → Finset Site := fun j => (cube (a * R)).filter fun x => 5 * u < δ j (pos R x) ∧ δ j (pos R x) ≤ 6 * u
  let J₀ : κ → Finset Site := fun j => (cube (a * R)).filter fun x => -(6 * u) ≤ δ j (pos R x) ∧ δ j (pos R x) < -(5 * u)
  have hin : ∀ j x, -(8 * u + 1) ≤ δ j (pos R x) → x ∈ cube (a * R) := fun j x hx => mem_cube_of_height (hδ.bdd j) hR1 hx
  have hI₀ : ∀ j x, x ∈ I₀ j ↔ 5 * u < δ j (pos R x) ∧ δ j (pos R x) ≤ 6 * u := fun j x => by
    rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hin j x (by linarith [h.1]), h⟩⟩
  have hJ₀ : ∀ j x, x ∈ J₀ j ↔ -(6 * u) ≤ δ j (pos R x) ∧ δ j (pos R x) < -(5 * u) := fun j x => by
    rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hin j x (by linarith [h.1]), h⟩⟩
  have hA₀ : ∀ j, ∀ x ∈ A₀ j, 8 * u < δ j (pos R x) := fun j x hx => (Finset.mem_filter.1 hx).2
  have hNA : ∀ z ∈ {z : κ × Site | z.2 ∈ sitesIn S k (Nn z.1)}, z.2 ∈ A₀ z.1 := by
    intro z hz
    have h3 : 8 * u < δ z.1 (pos R z.2) := hNn z.1 _ hz
    exact Finset.mem_filter.2 ⟨hin z.1 z.2 (by linarith), h3⟩
  -- the shares of the cells
  let cc := boxCopy F γ u a m
  let v := gv m s (boxSite F u a m) R
  let w := gw m s (boxSite F u a m) R
  have hv : ∀ i c, 0 ≤ v i c := fun i c => gv_nonneg _ _ _ _ i c
  have hw : ∀ i c, 0 ≤ w i c := fun i c => gw_nonneg hs0.le _ _ i c
  have hV : ∀ c, 0 < tot a R v c := g₀.tot_pos
  have hsum : ∀ j i, cvol (fibv cc v j) (fibv cc w j) i ≤ ((R : ℝ) ^ 3)⁻¹ := g₀.cvol_le
  let A : ℝ := Real.sqrt t * (R : ℝ) ^ 3 / S.fieldScale k
  have hS0 := fieldScale_pos S (k := k) hR1
  have hA : A ^ 2 = t * (R : ℝ) ^ 6 / S.fieldScale k ^ 2 := by
    simp only [A]; rw [div_pow, mul_pow, Real.sq_sqrt ht.le]; ring
  -- the residual of every copy
  have hres : ∀ j, t ^ 2 * ∑ y ∈ cube (a * R), ((R : ℝ) ^ 3)⁻¹ * (∑ i ∈ cube (a * R), ∑ c, (fibv cc v j i c + fibv cc w j i c) * kap S k y i ^ 2 -
      ∑ c, (∑ i ∈ cube (a * R), fibv cc v j i c * kap S k y i) ^ 2 / tot a R (fibv cc v j) c) < η' := by
    intro j
    have hkb : KernelBound C₀ pp R (kap S k) := (hkap k (by omega)).2
    have h1 := residual_le R m a ⌊2 * (R : ℝ) / m⌋₊ hR1 hm1 hmR (Nat.floor_le (by positivity)) (fibv cc v j) (fibv cc w j)
      (fibv_nonneg cc hv j) (fibv_nonneg cc hw j) (hsum j) (tot a R (fibv cc v j))
      (fun c => rfl) (fun c => g₀.tot_ge _) (fun c i i' => gv_closeN (boxSite F u a m) hm1 hmR hs0 _ i i') (kap S k) (kap_nonneg S k)
      (kap_comm S k) (kap_away S k) H η₁ B hH
      (hHtail R (kap S k) hR1 (kap_nonneg S k) hkb) (hBsq R (kap S k) hR1 (kap_nonneg S k) hkb)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h1.trans (add_le_add ?_ le_rfl)) (sq_nonneg t)) hmη
    refine (mul_le_mul_of_nonneg_left (g₀.sum_gw_le j) hB0).trans_eq ?_
    ring
  have hresn := eventually_all.2 fun j => resid_eventually S k a (fibCard cc j) (fibv cc v j) (fibv cc w j) (fibv_nonneg cc hv j)
    (fibv_nonneg cc hw j) (fun c => hV _) (hsum j) t A hA η' (hres j)
  -- distances
  have hdist : ∀ j x y, |δ j (pos R x) - δ j (pos R y)| ≤ (siteDist x y : ℝ) / R := fun j => pos_lipN (hδ.lip j) hR1
  have hdiam : ∀ x ∈ cube (a * R), ∀ y ∈ cube (a * R), (siteDist x y : ℝ) ≤ 2 * a * R := by
    intro x hx y hy
    have : siteDist x y ≤ 2 * ((a * R : ℕ) : ℤ) := by
      rw [mem_cube] at hx hy
      simp only [siteDist, abs_eq_max_neg]
      omega
    have h2 : (siteDist x y : ℝ) ≤ ((2 * ((a * R : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  have hsep : ∀ j x y, 2 * u ≤ |δ j (pos R x) - δ j (pos R y)| → 2 * u * R ≤ (siteDist x y : ℝ) := by
    intro j x y h
    have := h.trans (hdist j x y)
    rwa [le_div_iff₀ hR0] at this
  have hKκ : (Fintype.card κ : ℝ) * (max K₀ 0 + 1) ≤ K :=
    mul_le_mul_of_nonneg_right hκ1 (by have := le_max_right K₀ 0; linarith)
  have hlikI := lik_eventuallyN hμk I₀ A₀ (fun j => Finset.disjoint_left.2 fun x h1 h2 => by
      linarith [((hI₀ j x).1 h1).2, hA₀ j x h2]) (max K₀ 0) K hKκ fun j η => (hK₀ (S.β k) (S.μ k) hβk.1 hβk.2.le hμk R (I₀ j) (A₀ j) hR1
        (fun x hx y hy => hdiam x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1) (fun x hx y hy => hsep j x y (by
          rw [abs_sub_comm]
          exact le_trans (by linarith [((hI₀ j x).1 hx).2, hA₀ j y hy]) (le_abs_self _))) η).trans (le_max_left _ _)
  -- the patches
  let Γ := patchAll δ a M
  let z : Fin Γ.card → Site := fun g => patchCenter R M (numN Γ g).2
  let jj : Fin Γ.card → κ := fun g => (numN Γ g).1
  let l : ℕ := ⌈(R : ℝ) / M⌉₊ + 1
  let D : ℕ := ⌊c₁ * R⌋₊
  have hRM1 : (3 : ℝ) ≤ R / M := by rw [le_div_iff₀ hM0]; exact hRM
  have hl1 : (R : ℝ) / M ≤ l := by
    have := Nat.le_ceil ((R : ℝ) / M)
    simp only [l]; push_cast; linarith
  have hl2 : (l : ℝ) ≤ 3 * (R / M) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (R : ℝ) / M)
    simp only [l]; push_cast; linarith
  have hD1 : c₁ * R / 2 ≤ D := by
    have := Nat.lt_floor_add_one (c₁ * (R : ℝ))
    simp only [D]; linarith
  have hD2 : (D : ℝ) ≤ c₁ * R := Nat.floor_le (by positivity)
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD1
  have hMc : 6 ≤ c₁ * M := by
    have := (le_max_left _ _).trans hMX
    rwa [div_le_iff₀ hc₁0, mul_comm] at this
  have hMu : 2 / (M : ℝ) ≤ u / 2 := by
    have := (le_max_right _ _).trans hMX
    rw [div_le_iff₀ hu] at this
    rw [div_le_div_iff₀ hM0 two_pos]; linarith
  have hlD : l ≤ D := by
    exact_mod_cast hl2.trans ((ratio_le hR0 hM0 hMc).trans hD1)
  have hlR : l ≤ R := by
    exact_mod_cast hl2.trans (ratio_le_self hR0 hM3')
  have hzD : ∀ g, ∀ x ∈ cubeAt (z g) D, |δ (jj g) (pos R x)| ≤ 2 * u := by
    intro g x hx
    have h1 := patch_nearN (hδ.lip (jj g)) hR1 (mem_patchAll.1 (numN_mem Γ g)) hx
    have h2 : (D : ℝ) / R ≤ u / 2 := by
      rw [div_le_iff₀ hR0]
      exact hD2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le)
    linarith
  have hcov : ∀ j x, |δ j (pos R x)| ≤ 1 / R → ∃ g, jj g = j ∧ x ∈ cubeAt (z g) l := by
    intro j x hx
    obtain ⟨p, hp, hxp⟩ := patch_coverN (hδ.lip j) (hδ.bdd j) hu (le_trans (by norm_num) hM3 : 2 ≤ M) (by
      have : (M : ℝ) ≤ R := by linarith
      exact_mod_cast this) hx
    obtain ⟨g, hg⟩ := numN_surj Γ (x := (j, p)) (mem_patchAll.2 hp)
    refine ⟨g, by simp only [jj, hg], ?_⟩
    simp only [z, hg]
    exact hxp
  have hstab' : StableThrough μc (S.μ k) δ₄ ⌊cs * R⌋₊ := hstab k (by omega)
  have h2D : 2 * D ≤ ⌊cs * (R : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    have : c₁ * (R : ℝ) ≤ cs / 2 * R := mul_le_mul_of_nonneg_right (min_le_left _ _) hR0.le
    linarith
  set κ' : ℝ := |C₄| * (6 / (c₁ * M)) ^ 4 * (2 * E) with hκ'
  have hκ'0 : 0 ≤ κ' := by positivity
  -- the theorem for functions on finitely many spins
  set Q := probN (fun l => γ (numN (shellN F u a m) l).1) (fun l => gridLo m s (boxSite F u a m l)) (fun l => gridHi m s (boxSite F u a m l))
    (fun _ => noiseVar m s t) (fun y => bin fun c => (Real.sqrt (noiseVar m s t))⁻¹ * y c) S k with hQdef
  have hloc : ∀ x σ τ, AgreeN (fun _ => cube (a * R)) σ τ → Q x σ = Q x τ :=
    probN_local _ _ _ _ _ S k a hR1 g₀.box_bounds
  have hQb : ∀ x σ, 0 ≤ Q x σ ∧ Q x σ ≤ 1 := probN_bdd _ _ _ _ _ S k
  refine defect_leN (S.lawN κ k) Q (fun x => local_measurableN _ _ (hloc x)) (fun x σ => (hQb x σ).1)
    (fun x σ => (hQb x σ).2) A₀ _ _ hNA ε hε.le (fun B₀ hB₀ ηA ηB => ?_) f g hf hg hgi
  have hBδ : ∀ j, ∀ x ∈ B₀ j, δ j (pos R x) < -(8 * u) := fun j x hx => hOut j _ (hB₀ j x hx)
  have hlikJ := lik_eventuallyN hμk J₀ B₀ (fun j => Finset.disjoint_left.2 fun x h1 h2 => by
      linarith [((hJ₀ j x).1 h1).1, hBδ j x h2]) (max K₀ 0) K hKκ fun j η => (hK₀ (S.β k) (S.μ k) hβk.1 hβk.2.le hμk R (J₀ j) (B₀ j) hR1
        (fun x hx y hy => hdiam x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1) (fun x hx y hy => hsep j x y (by
          exact le_trans (by linarith [((hJ₀ j x).1 hx).1, hBδ j y hy]) (le_abs_self _))) η).trans (le_max_left _ _)
  refine defect_limitN hμk Q (fun _ => cube (a * R)) hloc (fun x σ => (hQb x σ).1) A₀ B₀ ηA ηB ε ?_
  filter_upwards [hresn, hlikI, hlikJ, PinsAux.eventually_subset_cube (cube (a * R)),
    eventually_all.2 fun j => PinsAux.eventually_subset_cube (B₀ j)] with n h1 h2 h3 hΛ hBΛ
  have hAΛ : ∀ j, A₀ j ⊆ cube n := fun j => (Finset.filter_subset _ _).trans hΛ
  set W := boxN κ (S.β k) (cube n) with hW
  have hWp : ∀ σ, W σ = ∏ j, boxWeight (S.β k) (cube n) 0 (part j σ) := boxN_eq _ _
  have hJn := copyJ_nonneg (κ := κ) (bondJ_nonneg hβk.1.le (cube n))
  have hJs := copyJ_symm (κ := κ) (bondJ_symm (S.β k) (cube n))
  let IN := allIn (cube n) I₀
  let AN := allIn (cube n) A₀
  have hlo : ∀ a σ, Real.exp (-K) ≤ lik IN AN W a σ := fun a σ => (h2 a σ).1
  have hhi : ∀ a σ, lik IN AN W a σ ≤ Real.exp K := fun a σ => (h2 a σ).2
  have hoscn : ∀ g, ∀ P : Finset (κ × cube n), Disjoint (insideN (cube n) (jj g) (cubeAt (z g) D)) P → ∀ η : Row (κ × cube n),
      obsMean (prec (locN cc hΛ : Fin (cnt a R _) → κ × cube n) (amp v w A)) (pinW P η W)
        (fun y => oscW (insideN (cube n) (jj g) (cubeAt (z g) l)) (tiltW y (pinW P η W)) (extr IN AN W)) ≤ κ' := by
    intro g P hP η
    have hmono : Monotone (extr IN AN W) := extr_mono _ hJn 0 _ _ K hlo hhi
    have hsub : cubeAt (z g) D ⊆ cube n := fun x hx => hΛ (hin (jj g) x (by linarith [(abs_le.1 (hzD g x hx)).1]))
    have h5 := osc_copies (κ := κ) (β := S.β k) (n := n) (D := D) (l := l) (N := 4) (T := 1 / scaleU μc l) (C := C₄) hlD
      (fun z Λ hsub h P η hP f hf hfl τ hτ hτ' => hosc (S.β k) (S.μ k) hβk.1 (hk₆ k (by omega)) hβk.2.le hμk ⌊cs * (R : ℝ)⌋₊ D l l z hstab'
        (Nat.le_add_left 1 _) hlD h2D (Nat.le_add_left 1 _) Λ hsub h P η hP f hf hfl τ hτ hτ')
      (jj g) (z g) hsub P hP η (extr IN AN W) hmono
      (fun σ τ h => extr_congr _ _ _ fun x hx => h x fun hx' => by
        have h6 := ((hI₀ _ _).1 (mem_allIn.1 hx)).1
        have h7 := hzD g _ hx'.2
        rw [← hx'.1] at h7
        linarith [(abs_le.1 h7).2]) (prec (locN cc hΛ : Fin (cnt a R _) → κ × cube n) (amp v w A))
      (prec_nonneg _ _) (fun x hxj hx => ?_)
    · refine h5.trans ?_
      have h6 := abs_oscW_le (pinW_nonneg (boxN_nonneg (κ := κ) (S.β k) (cube n)) P η)
        (insideN (cube n) (jj g) (cubeAt (z g) D)) hE0.le (abs_extr_le IN AN _ K hlo hhi)
      have h7 : ((max l l : ℕ) : ℝ) / D ≤ 6 / (c₁ * M) := by
        rw [max_self, div_le_div_iff₀ hD0 (by positivity)]
        have h8 : (l : ℝ) * (c₁ * M) ≤ 3 * (R / M) * (c₁ * M) := mul_le_mul_of_nonneg_right hl2 (by positivity)
        have h9 : 3 * ((R : ℝ) / M) * (c₁ * M) = 3 * (c₁ * R) := by field_simp
        linarith
      calc C₄ * (((max l l : ℕ) : ℝ) / D) ^ 4 * _ ≤ |C₄| * (((max l l : ℕ) : ℝ) / D) ^ 4 * (2 * E) := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (((max l l : ℕ) : ℝ) / D) ^ 4)]
            exact mul_le_mul_of_nonneg_left h6 (by positivity)
        _ ≤ κ' := by rw [hκ']; gcongr
    · -- the precision
      have h8 : |δ x.1 (pos R x.2.1)| ≤ 2 * u := by rw [hxj]; exact hzD g _ hx
      have h9 : x.2.1 ∈ cube (a * R) := hin x.1 _ (by linarith [(abs_le.1 h8).1])
      rw [prec_dataN cc A hΛ hv hw, ite_eq_left h9, g₀.cvol_full h8, hA, fieldScale_sq]
      refine (hprec k (by omega) l (Nat.le_add_left 1 _) hlR).trans ?_
      have hchi := chi_pos S k
      have hl0 : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hl1
      have h10 : (R : ℝ) / l ≤ M := by
        rw [div_le_iff₀ hl0, mul_comm]
        rwa [div_le_iff₀ hM0] at hl1
      have h11 : t * (R : ℝ) ^ 6 / ((R : ℝ) ^ 3 * S.chi k) * ((R : ℝ) ^ 3)⁻¹ = t / S.chi k := by field_simp
      rw [h11, ht_def]
      refine div_le_div_of_nonneg_right ?_ hchi.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h10 3) hc₂.le
  have hbw : ∀ ρ, 0 < boxWeight (S.β k) (cube n) 0 ρ := fun ρ => ising_pos _ _ ρ
  have hmomN := moments_copies cc A hΛ hWp hbw hv hw Am₁ Am (mul_le_mul_of_nonneg_right hκ3 (abs_nonneg _))
    fun j => hmom k (by omega) (cube n) n rfl hΛ (fibCard cc j) (fibv cc v j) (fibv cc w j) (fibv_nonneg cc hv j) (fibv_nonneg cc hw j)
      (hsum j) A hA
  have hresN := resid_copies cc A hΛ hWp hbw hv hw hV η' η hη'0.le (by
      rw [hη', mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left hκ3 hη.le) fun j => h1 j hΛ
  have h5 := pattern_bound_gen (copyJ (κ := κ) (bondJ (S.β k) (cube n))) hJs hJn (fun x => δ x.1 (pos R x.2.1)) u (1 / R) hu (by linarith)
    (fun x y hxy => by
      have hj : x.1 = y.1 := by by_contra h; exact hxy (ite_eq_right h)
      have hb : bondJ (S.β k) (cube n) x.2 y.2 ≠ 0 := fun h => hxy (by unfold copyJ; rw [ite_eq_left hj, h])
      have hadj : Adj x.2.1 y.2.1 := by by_contra h; exact hb (ite_eq_right h)
      rw [← hj]
      exact (hdist x.1 _ _).trans (div_le_div_of_nonneg_right (by exact_mod_cast siteDist_of_adj hadj) hR0.le))
    (locN cc hΛ : Fin (cnt a R _) → κ × cube n) (amp v w A) (proj a R v) (proj_orth hv hV) bin hbin Am η ε₁ hgood hmomN hresN
    (fun x σ τ h => binProb_congrN cc hΛ hv hV bin x fun y ⟨c, hc, hc'⟩ => h y (by rw [← hc]; exact g₀.gv_support hc'))
    IN (allIn (cube n) J₀) AN (allIn (cube n) B₀) (fun x => mem_allIn.trans (hI₀ _ _)) (fun x => mem_allIn.trans (hJ₀ _ _))
    (fun x hx => hA₀ _ _ (mem_allIn.1 hx)) (fun x hx => hBδ _ _ (mem_allIn.1 hx)) K hK0 hlo hhi
    (fun a σ => (h3 a σ).1) (fun a σ => (h3 a σ).2)
    (fun g => insideN (cube n) (jj g) (cubeAt (z g) l)) (fun g => insideN (cube n) (jj g) (cubeAt (z g) D))
    (fun g x hx => by
      rw [mem_insideN, mem_cubeAt] at *
      exact ⟨hx.1, cube_subset hlD hx.2⟩)
    (fun x hx => by
      obtain ⟨g, hg1, hg2⟩ := hcov x.1 x.2.1 hx
      exact ⟨g, mem_insideN.2 ⟨hg1.symm, hg2⟩⟩) κ' hoscn (fun x => ηA x.1 x.2.1) fun x => ηB x.1 x.2.1
  have hQ : ∀ x (σ : Row (κ × cube n)), Q x (extR (cube n) σ) = binProb (locN cc hΛ) (amp v w A) (proj a R v) bin x σ := fun x σ =>
    prob_eqN S k g₀ ht bin hbin x hΛ σ
  have hpA := patN_ext hAΛ ηA
  have hpB := patN_ext hBΛ ηB
  unfold meanN
  simp only [hQ, hpA, hpB]
  refine h5.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg
    (meanW_nonneg (boxN_nonneg (κ := κ) (S.β k) (cube n)) fun σ => pat_nonneg _ _ _)
    (meanW_nonneg (boxN_nonneg (κ := κ) (S.β k) (cube n)) fun σ => pat_nonneg _ _ _)))
  have h6 : Real.exp (2 * K) ^ 2 = E ^ 4 := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h7 : Real.exp (2 * K) ^ 2 * ((Γ.card : ℝ) * (E * κ')) ≤ ε / 2 := by
    rw [h6]
    have hcard : (Γ.card : ℝ) ≤ n₁ * ((2 * a + 1) * M) ^ 3 :=
      (patchAll_card δ (by omega)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc E ^ 4 * ((Γ.card : ℝ) * (E * κ')) ≤ E ^ 4 * (n₁ * ((2 * a + 1) * M) ^ 3 * (E * κ')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)
      _ = n₁ * (E ^ 4 * (((2 * a + 1) * M) ^ 3 * (E * κ'))) := by ring
      _ ≤ n₁ * (ε / 2 / n₁) := mul_le_mul_of_nonneg_left hMε hn₁0.le
      _ = ε / 2 := mul_div_cancel₀ _ hn₁0.ne'
  linarith

end ReadingsAux
end IsingCompleteness
