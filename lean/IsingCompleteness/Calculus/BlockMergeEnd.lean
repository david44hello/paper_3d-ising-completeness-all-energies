-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockMergeOne

/-!
# Clusters that move together: families

Every pair of members of the two families gives one symbol, the difference of the function of the groups and the function of the clusters. It vanishes near the localized vectors, so the operator of the pair is negligible, with a factor that is a moment of the densities. The moments are summable over rows and
columns, so the Schur test gives the theorem for the families.
-/

@[expose] public section

namespace IsingCompleteness.Merge
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Quant LimB Steps

/-! ### The maps for the groups -/

section maps
variable {n n' : ℕ}

/-- The displacements of the base points of the clusters from those of their groups. -/
def disp (π : Fin n' → Fin n) (z : Fin n → Plane) (y : Fin n' → Plane) (i : Fin n') : ℝ × ℝ := ((y i).1 - (z (π i)).1, (y i).2 - (z (π i)).2)

theorem groupVars_eq (π : Fin n' → Fin n) (z : Fin n → Plane) (y : Fin n' → Plane) (L L' : ℝ) (l : Fin n' → Pt) : groupVars π z y L L' l = gL π (disp π z y) L L' l := by
  funext j
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change ∑ i with π i = j, ((L / L') • (l i).2.2 + ((l i).1 / L') • (!₂[(y i).1 - (z j).1, (y i).2 - (z j).2] : Graf.V2)) =
    ∑ i with π i = j, ((L / L') • (l i).2.2 + ((l i).1 / L') • (!₂[(disp π z y i).1, (disp π z y i).2] : Graf.V2))
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 := (Finset.mem_filter.1 hi).2
  subst h1
  rfl

theorem gL_id {L : ℝ} (hL : L ≠ 0) (l : Fin n → Pt) : gL (id : Fin n → Fin n) (fun _ => 0) L L l = l := by
  have h0 : (!₂[((0 : ℝ × ℝ)).1, ((0 : ℝ × ℝ)).2] : Graf.V2) = 0 := by ext k; fin_cases k <;> simp
  funext j
  rw [gL_apply]
  have h1 : (Finset.univ.filter fun i : Fin n => id i = j) = {j} := by ext i; simp
  rw [h1]
  simp only [Finset.sum_singleton, h0, smul_zero, add_zero, div_self hL, one_smul]

theorem sL_id {L : ℝ} (hL : L ≠ 0) (a : Fin n → BPar) : sL (id : Fin n → Fin n) (fun _ => 0) L L a = a := by
  funext i
  rw [sL_apply]
  simp [div_self hL]

variable {S : ScalingSequence} {T : ScalingLimit S}

/-- The motions of the groups are motions of the clusters. -/
theorem expoN_group (π : Fin n' → Fin n) (z : Fin n → Plane) (y : Fin n' → Plane) {L L' : ℝ} (hL : 0 < L) (hL' : 0 < L') (a : Fin n → BPar) :
    T.expoN (z ∘ π) L' (a ∘ π) = T.expoN y L (sL π (disp π z y) L L' a) := by
  unfold ScalingLimit.expoN
  congr 1
  funext i
  have e1 : (z ∘ π) i = y i + (z (π i) - y i) := by rw [add_sub_cancel]; rfl
  rw [e1, T.expo_base, T.expo_scale (y i) L L' hL hL', sL_apply]
  congr 1
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  simp only [disp, Function.comp_apply, Prod.fst_sub, Prod.snd_sub]
  ring

end maps

/-! ### Sums of data -/

section data
variable {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {𝔾 : LocGroup (Fin n → E₁) (Quant.Par n)} {h : ℝ} (Γ : LocRep 𝔾 h X)

theorem op_add (σ τ : Dat (Quant.Par n) (Bd X)) (x : X) : (σ.add τ).op Γ x = σ.op Γ x + τ.op Γ x := by
  have h1 : ∀ a, ‖Γ.G a x‖ ≤ ‖x‖ * (1 + ‖a‖) ^ 0 := fun a => by rw [Γ.norm_G, pow_zero, mul_one]
  exact Dat.integral_add_data σ τ (φ := fun p => (σ.add τ).f p (Γ.G ((σ.add τ).j p) x)) (σ.int_app (Γ.cont_G x) h1) (τ.int_app (Γ.cont_G x) h1)

theorem op_neg (σ : Dat (Quant.Par n) (Bd X)) (x : X) : (Dat.smul (-1) σ).op Γ x = -σ.op Γ x := by
  have h1 : (Dat.smul (-1) σ).op Γ x = ∫ p, -(σ.f p (Γ.G (σ.j p) x)) ∂σ.μ := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change ((-1 : ℂ) • σ.f p) (Γ.G (σ.j p) x) = _
    rw [_root_.smul_apply, neg_one_smul]
  rw [h1, integral_neg]; rfl

theorem comm_add {σ τ : Dat (Quant.Par n) (Bd X)} (hσ : σ.Comm Γ) (hτ : τ.Comm Γ) : (σ.add τ).Comm Γ := fun p a x => by
  rcases p with p | p
  · exact hσ p a x
  · exact hτ p a x

theorem comm_neg {σ : Dat (Quant.Par n) (Bd X)} (hσ : σ.Comm Γ) : (Dat.smul (-1) σ).Comm Γ := fun p a x => by
  change ((-1 : ℂ) • σ.f p) (Γ.G a x) = Γ.G a (((-1 : ℂ) • σ.f p) x)
  rw [_root_.smul_apply, _root_.smul_apply, map_smul, hσ p a x]

end data

section families
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

theorem unit_sum_le (s : Finset Unit) (f : Unit → ℝ) (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s, f x ≤ f () :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun x _ _ => hf x).trans (le_of_eq (Fintype.sum_unique f))

/-- A family with one member. -/
noncomputable def sgl {n : ℕ} (x : T.HH (Fin n)) : T.Fam (Idx.pts Unit n) := ⟨fun _ => x, fam_mem (C := ‖x‖ ^ 2) fun s => unit_sum_le s (fun _ => ‖x‖ ^ 2) fun _ => sq_nonneg _⟩

theorem cmp_sgl {n : ℕ} (x : T.HH (Fin n)) : cmp (sgl x) () = x := rfl

theorem sgl_norm {n : ℕ} (x : T.HH (Fin n)) : ‖sgl x‖ ≤ ‖x‖ := fam_norm_le (norm_nonneg _) fun s => unit_sum_le s (fun _ => ‖x‖ ^ 2) fun _ => sq_nonneg _

theorem sgl_sub {n : ℕ} (x x' : T.HH (Fin n)) : sgl x - sgl x' = sgl (x - x') := lp.ext rfl

/-- **The members of a state are states**, with sizes whose squares are summable. -/
theorem sizes {W : Type} {n : ℕ} {c L Y q r : ℝ} {y : W → Fin n → Plane} {v : T.Fam (Idx.pts W n)} (h : IsState Em c L Y q (ptReg y r) v) : ∃ p : W → ℝ, (∀ w, 0 ≤ p w) ∧ (∀ s : Finset W, ∑ w ∈ s, p w ^ 2 ≤ (3 * q) ^ 2) ∧
    ∀ w, IsState Em c L Y (p w) (ptReg (fun _ : Unit => y w) r) (sgl (cmp v w)) := by
  obtain ⟨u, hu, hvu⟩ := h.energy
  set ε := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hq : 0 ≤ q := (norm_nonneg v).trans h.norm
  set t : W → ℝ := fun w => ‖Em.emb (Fin n) (cmp v w) - S.KE ω (balls (y w) fun _ => r) (Em.emb (Fin n) (cmp v w))‖ with ht
  have hts : Summable fun w : W => t w ^ 2 := h.summable
  have htt : ∑' w : W, t w ^ 2 ≤ (q * ε) ^ 2 := h.tail
  set e : W → ℝ := fun w => ‖cmp (v - u) w‖ with he
  have ht0 : ∀ w, 0 ≤ t w := fun w => norm_nonneg _
  have he0 : ∀ w, 0 ≤ e w := fun w => norm_nonneg _
  refine ⟨fun w => ‖cmp v w‖ + ε⁻¹ * e w + ε⁻¹ * t w, fun w => by have := ht0 w; have := he0 w; positivity, fun s => ?_, fun w => ?_⟩
  · have h1 : ∑ w ∈ s, ‖cmp v w‖ ^ 2 ≤ q ^ 2 := (fam_sum_sq_le v s).trans (pow_le_pow_left₀ (norm_nonneg _) h.norm 2)
    have h2 : ∑ w ∈ s, e w ^ 2 ≤ (q * ε) ^ 2 := (fam_sum_sq_le (v - u) s).trans (pow_le_pow_left₀ (norm_nonneg _) hvu 2)
    have h3 : ∑ w ∈ s, t w ^ 2 ≤ (q * ε) ^ 2 := (hts.sum_le_tsum s fun _ _ => sq_nonneg _).trans htt
    have h4 : ∀ w, (‖cmp v w‖ + ε⁻¹ * e w + ε⁻¹ * t w) ^ 2 ≤ 3 * (‖cmp v w‖ ^ 2 + (ε⁻¹) ^ 2 * e w ^ 2 + (ε⁻¹) ^ 2 * t w ^ 2) := fun w => by
      nlinarith [sq_nonneg (‖cmp v w‖ - ε⁻¹ * e w), sq_nonneg (‖cmp v w‖ - ε⁻¹ * t w), sq_nonneg (ε⁻¹ * e w - ε⁻¹ * t w)]
    refine (Finset.sum_le_sum fun w _ => h4 w).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 : (ε⁻¹) ^ 2 * (q * ε) ^ 2 = q ^ 2 := by field_simp
    have h6 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ε⁻¹)
    have h7 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ε⁻¹)
    rw [h5] at h6 h7
    nlinarith
  · set p := ‖cmp v w‖ + ε⁻¹ * e w + ε⁻¹ * t w with hp
    have a1 : 0 ≤ ε⁻¹ * e w := by have := he0 w; positivity
    have a2 : 0 ≤ ε⁻¹ * t w := by have := ht0 w; positivity
    have a3 : e w ≤ p * ε := by
      have : e w = ε⁻¹ * e w * ε := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (cmp v w)]) hε0.le
    have a4 : t w ≤ p * ε := by
      have : t w = ε⁻¹ * t w * ε := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (cmp v w)]) hε0.le
    refine ⟨fun _ => h.occupied w, ⟨sgl (cmp u w), fun _ => hu w, ?_⟩, (sgl_norm _).trans (by linarith), (hasSum_fintype fun _ : Unit => t w ^ 2).summable, ?_⟩
    · rw [sgl_sub]
      exact (sgl_norm _).trans a3
    · have a5 : ∑' _ : Unit, t w ^ 2 = t w ^ 2 := tsum_eq_single () fun x hx => absurd (Subsingleton.elim x ()) hx
      exact (le_of_eq a5).trans (pow_le_pow_left₀ (ht0 w) a4 2)

set_option maxHeartbeats 1600000 in
/-- The theorem for fixed numbers of groups and clusters. -/
theorem merge_fix (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (n n' : ℕ) (K : ℕ → ℝ) (s R : ℝ), 0 < s → s ≤ P.ε₀ → ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ L ≥ L₀, ∀ (L' : ℝ) (W W' : Type) (π : Fin n' → Fin n) (z : W → Fin n → Plane)
    (y : W → Fin n' → Plane) (y' : W' → Fin n' → Plane) (F : W → W' → (Fin n → Pt) → ℂ) (F' : W → W' → (Fin n' → Pt) → ℂ) (A q : ℝ) (v : T.Fam (Idx.pts W n')) (u : T.Fam (Idx.pts W' n')), L ≤ L' → L' ≤ 2 * L → Function.Surjective π →
      (∀ w w', ContDiff ℝ (⊤ : ℕ∞) (F w w') ∧ HasCompactSupport (F w w')) → (∀ w w' l, F w w' l ≠ 0 → ∀ i, ‖l i‖ ≤ R) →
      (∀ N w l, ∀ s : Finset W', ∑ w' ∈ s, ‖iteratedFDeriv ℝ N (fun l => F w w' (groupVars π (z w) (y w) L L' l)) l‖ ≤ K N * A * L ^ (P.δ * N)) →
      (∀ N w' l, ∀ s : Finset W, ∑ w ∈ s, ‖iteratedFDeriv ℝ N (fun l => F w w' (groupVars π (z w) (y w) L L' l)) l‖ ≤ K N * A * L ^ (P.δ * N)) →
      IsBlk P K L A y y' F' → IsState Em c L (21 / 20 * P.Y) q (ptReg y (s * L)) v →
        (∀ w w' l, Room P.m P.Y (1 / 8) l → (∀ i, ‖(l i).2.2‖ ≤ C₁ * s) → F' w w' l = F w w' (groupVars π (z w) (y w) L L' l)) →
          (∀ w', (Summable fun w => ∫ a, hatF (F w w') a • T.expoN (z w ∘ π) L' (a ∘ π) (v w)) ∧ u w' = ∑' w, ∫ a, hatF (F w w') a • T.expoN (z w ∘ π) L' (a ∘ π) (v w)) → ‖u - blkOp T y L F' v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, hsingle⟩ := single Em (P := P) hIn hω hm
  refine ⟨C₁, hC₁, fun n n' K s R hs hsε c hc N => ?_⟩
  have hY : 0 < P.Y := P.m_pos.trans_le P.Y_large
  set d : ℕ := 10 * (n + n') + 4 with hd
  obtain ⟨M, C, L₀, hC, hL₀, hsing⟩ := hsingle n' s hs hsε c hc N d
  set R₁ : ℝ := |R| + (2 * P.Y + |K 0|) with hR₁
  have hR₁0 : 0 ≤ R₁ := by positivity
  obtain ⟨C₂, hC₂, hmom⟩ := mom_sum n n' (M + 1) R₁ hR₁0
  obtain ⟨C₃, hC₃, hmom'⟩ := mom_sum n' n' (M + 1) R₁ hR₁0
  set Kt : ℝ := ∑ k ∈ Finset.range (M + 1 + d + 1), |K k| with hKt
  have hKt0 : 0 ≤ Kt := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C * (3 * ((C₂ + C₃) * (4 * Kt))), L₀, by positivity, fun L hL L' W W' π z y y' F F' A q v u hLL hL2 hπ hF hsupp hrow hcol hblk hv hF' hu => ?_⟩
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hLp : 0 < L := by linarith
  have hLp' : 0 < L' := hLp.trans_le hLL
  have hLne : L ≠ 0 := hLp.ne'
  have hA := hblk.amp
  have hmat := hblk.mat
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  set g := L ^ (P.δ * ((M + 1 : ℕ) + d)) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos hLp _
  -- the bounds of the derivatives
  set B : ℕ → ℝ := fun k => |K k| * A * L ^ (P.δ * k) with hB
  have hBle : ∀ k : ℕ, K k * A * L ^ (P.δ * k) ≤ B k := fun k => by
    have := le_abs_self (K k)
    have : 0 ≤ L ^ (P.δ * k) := Real.rpow_nonneg hLp.le _
    simp only [hB]
    gcongr
  have hBg : ∀ k : ℕ, k ≤ M + 1 + d → B k ≤ Kt * A * g := fun k hk => by
    have h1 : |K k| ≤ Kt := Finset.single_le_sum (f := fun k => |K k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    have h2 : L ^ (P.δ * k) ≤ g := by
      refine rpow_le_rpow_of hL1 (mul_le_mul_of_nonneg_left ?_ P.δ_pos.le)
      exact_mod_cast hk
    simp only [hB]
    gcongr
  have hfour : ∀ C' : ℝ, 0 ≤ C' → ∀ k : ℕ, k ≤ n + n' → C' * (B 0 + B (5 * k + 1) + B (M + 1 + (5 * k + 1)) + B (M + 1 + (5 * k + 1) + (5 * k + 1))) ≤ C' * (4 * Kt) * (A * g) := fun C' hC' k hk => by
    have h0 := hBg 0 (by omega)
    have h1 := hBg (5 * k + 1) (by omega)
    have h2 := hBg (M + 1 + (5 * k + 1)) (by omega)
    have h3 := hBg (M + 1 + (5 * k + 1) + (5 * k + 1)) (by omega)
    calc _ ≤ C' * (Kt * A * g + Kt * A * g + Kt * A * g + Kt * A * g) := mul_le_mul_of_nonneg_left (by linarith) hC'
      _ = _ := by ring
  -- the moments
  set D : W → Fin n' → ℝ × ℝ := fun w => disp π (z w) (y w) with hD
  have hFs : ∀ w w', ContDiff ℝ (⊤ : ℕ∞) (F w w') := fun w w' => (hF w w').1
  have hFc : ∀ w w', HasCompactSupport (F w w') := fun w w' => (hF w w').2
  have hFs' : ∀ w w', ContDiff ℝ (⊤ : ℕ∞) (F' w w') := hblk.smooth
  have hFc' : ∀ w w', HasCompactSupport (F' w w') := hmat.compact
  have hR : ∀ w w' x, F w w' x ≠ 0 → ∀ i, ‖x i‖ ≤ R₁ := fun w w' x hx i => (hsupp w w' x hx i).trans ((le_abs_self R).trans (le_add_of_nonneg_right (by positivity)))
  have hR' : ∀ w w' x, F' w w' x ≠ 0 → ∀ i, ‖x i‖ ≤ R₁ := fun w w' x hx i => ((norm_le_pi_norm x i).trans (hmat.supp w w' x hx)).trans (le_add_of_nonneg_left (abs_nonneg R))
  set U₀ := sL (id : Fin n' → Fin n') (fun _ => 0) L L with hU₀
  set b : W → W' → ℝ := fun w w' => momF (F w w') (sL π (D w) L L') (M + 1) + momF (F' w w') U₀ (M + 1) with hb
  have hb0 : ∀ w w', 0 ≤ b w w' := fun w w' => add_nonneg (momF_nonneg _ _ _) (momF_nonneg _ _ _)
  set Bt := (C₂ + C₃) * (4 * Kt) * (A * g) with hBt
  have hBt0 : 0 ≤ Bt := by positivity
  have hid : ∀ (f : (Fin n' → Pt) → ℂ), (fun l => f (gL (id : Fin n' → Fin n') (fun _ => 0) L L l)) = f := fun f => funext fun l => by rw [gL_id hLne]
  have hbr : ∀ w, ∀ t : Finset W', ∑ w' ∈ t, b w w' ≤ Bt := fun w t => by
    simp only [hb]
    rw [Finset.sum_add_distrib]
    have h1 := hmom π hπ W' t (F w) (fun _ => D w) L L' B hLp hLL hL2 (hFs w) (hFc w) (hR w) fun k l => by
      simp only [hD, ← groupVars_eq]
      exact (hrow k w l t).trans (hBle k)
    have h2 := hmom' id Function.surjective_id W' t (F' w) (fun _ _ => 0) L L B hLp le_rfl (by linarith) (hFs' w) (hFc' w) (hR' w) fun k l => by
      simp only [hid]
      exact (hblk.row k w l t).trans (hBle k)
    have h3 := hfour C₂ hC₂ n (by omega)
    have h4 := hfour C₃ hC₃ n' (by omega)
    calc _ ≤ C₂ * (4 * Kt) * (A * g) + C₃ * (4 * Kt) * (A * g) := add_le_add (h1.trans h3) (h2.trans h4)
      _ = Bt := by rw [hBt]; ring
  have hbc : ∀ w', ∀ t : Finset W, ∑ w ∈ t, b w w' ≤ Bt := fun w' t => by
    simp only [hb]
    rw [Finset.sum_add_distrib]
    have h1 := hmom π hπ W t (fun w => F w w') D L L' B hLp hLL hL2 (fun w => hFs w w') (fun w => hFc w w') (fun w => hR w w') fun k l => by
      simp only [hD, ← groupVars_eq]
      exact (hcol k w' l t).trans (hBle k)
    have h2 := hmom' id Function.surjective_id W t (fun w => F' w w') (fun _ _ => 0) L L B hLp le_rfl (by linarith) (fun w => hFs' w w') (fun w => hFc' w w') (fun w => hR' w w') fun k l => by
      simp only [hid]
      exact (hblk.col k w' l t).trans (hBle k)
    have h3 := hfour C₂ hC₂ n (by omega)
    have h4 := hfour C₃ hC₃ n' (by omega)
    calc _ ≤ C₂ * (4 * Kt) * (A * g) + C₃ * (4 * Kt) * (A * g) := add_le_add (h1.trans h3) (h2.trans h4)
      _ = Bt := by rw [hBt]; ring
  -- the entries
  obtain ⟨p, hp0, hpsum, hpst⟩ := sizes Em hv
  set lam := C * L ^ (-((N : ℝ) + P.δ * ((M + 1 : ℕ) + d))) with hlam
  have hlam0 : 0 ≤ lam := mul_nonneg hC (Real.rpow_nonneg hLp.le _)
  set e₁ : W → W' → T.HH (Fin n') := fun w w' => ∫ a, hatF (F w w') a • T.expoN (z w ∘ π) L' (a ∘ π) (cmp v w) with he₁
  set e₂ : W → W' → T.HH (Fin n') := fun w w' => T.quant (y w) L (F' w w') (cmp v w) with he₂
  have hentry : ∀ w w', ‖e₁ w w' - e₂ w w'‖ ≤ lam * (b w w' * p w) := fun w w' => by
    set Γ := Gam T (y w) L hLne with hΓ
    set σ₁ := datL (T.HH (Fin n')) (hFs w w') (hFc w w') (sL π (D w) L L') with hσ₁
    set σ₂ := datL (T.HH (Fin n')) (hFs' w w') (hFc' w w') U₀ with hσ₂
    have h1 : σ₁.op Γ (cmp v w) = e₁ w w' := by
      rw [hσ₁, op_datL]
      simp only [he₁, hD, expoN_group π (z w) (y w) hLp hLp']
    have h2 : σ₂.op Γ (cmp v w) = e₂ w w' := by
      rw [hσ₂, op_datL]
      simp only [hU₀, sL_id hLne]
      exact (Blk.quant_spec T (Blk.hatF_integrable (hFs' w w') (hFc' w w')) (y w) L (cmp v w)).symm
    have h3 := hsing L hL hLne (fun _ => y w) (p w) (sgl (cmp v w)) (hpst w) (σ₁.add (Dat.smul (-1) σ₂)) (comm_add Γ (comm_datL _ _ _ _ _ _) (comm_neg Γ (comm_datL _ _ _ _ _ _))) fun l hl1 hl2 => by
      have a1 : (σ₁.add (Dat.smul (-1) σ₂)).sym l = σ₁.sym l + (-1 : ℂ) • σ₂.sym l := by
        unfold Dat.sym
        rw [Dat.symL_add, Dat.symL_smul]
      have a2 := sym_datL (T.HH (Fin n')) (hFs w w') (hFc w w') (sL π (D w) L L') (Λ := gL π (D w) L L') (fun l a => gL_dual l a) l
      have a3 := sym_datL (T.HH (Fin n')) (hFs' w w') (hFc' w w') U₀ (Λ := gL (id : Fin n' → Fin n') (fun _ => 0) L L) (fun l a => gL_dual l a) l
      have a4 := hF' w w' (eP (Fin n') l) hl1 hl2
      rw [groupVars_eq] at a4
      rw [a1, hσ₁, hσ₂, a2, a3, gL_id hLne, a4, neg_one_smul, add_neg_cancel]
    rw [cmp_sgl, op_add, op_neg, h1, h2, ← sub_eq_add_neg] at h3
    refine h3.trans ?_
    have h4 : (σ₁.add (Dat.smul (-1) σ₂)).momN (M + 1) ≤ b w w' := by
      rw [Dat.momN_add, Dat.momN_smul, norm_neg, norm_one, one_mul]
      exact add_le_add (mom_datL _ _ _ _ _) (mom_datL _ _ _ _ _)
    have h5 : 0 ≤ L ^ (-((N : ℝ) + P.δ * ((M + 1 : ℕ) + d))) := Real.rpow_nonneg hLp.le _
    have h6 := hp0 w
    calc _ ≤ C * b w w' * L ^ (-((N : ℝ) + P.δ * ((M + 1 : ℕ) + d))) * p w := by gcongr
      _ = _ := by rw [hlam]; ring
  -- the Schur test for the numbers
  obtain ⟨pv, hpv, hpvn⟩ := Blk.exists_lp (F := fun _ : W => ℂ) (fun w => (p w : ℂ)) ((3 * q) ^ 2) fun t => by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact hpsum t
  have hpvn' : ‖pv‖ ≤ 3 * q := le_of_abs_le (abs_le_of_sq_le_sq hpvn (by positivity))
  obtain ⟨Q, hQ, hQa⟩ := Blk.schur (E := fun _ : W => ℂ) (F := fun _ : W' => ℂ) (fun w w' => ((b w w' : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) b Bt hBt0
    (fun w w' x => by rw [_root_.smul_apply, ContinuousLinearMap.id_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hb0 w w')]) hb0 hbr hbc
  have hQs : ∀ w', (Summable fun w => b w w' * p w) ∧ ‖Q pv w'‖ = ∑' w, b w w' * p w := fun w' => by
    obtain ⟨h1, h2⟩ := hQa pv w'
    have h3 : ∀ w, (((b w w' : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) (pv w) = ((b w w' * p w : ℝ) : ℂ) := fun w => by
      rw [_root_.smul_apply, ContinuousLinearMap.id_apply, hpv, smul_eq_mul, Complex.ofReal_mul]
    have h4 : ∀ w, 0 ≤ b w w' * p w := fun w => mul_nonneg (hb0 _ _) (hp0 _)
    simp only [h3] at h1 h2
    simp only [Complex.norm_real, Real.norm_of_nonneg (h4 _)] at h1
    refine ⟨h1, ?_⟩
    rw [h2, ← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg h4)]
  -- the families
  obtain ⟨C', hap⟩ := blk_apply (T := T) (P := P) K n'
  have hcomp : ∀ w', ‖cmp (u - blkOp T y L F' v) w'‖ ≤ lam * ‖Q pv w'‖ := fun w' => by
    obtain ⟨h1, h2, -⟩ := (hap L hL1 W W' n' y y' F' A le_rfl hblk).2 v w'
    obtain ⟨h3, h4⟩ := hu w'
    have h1' : Summable fun w => e₂ w w' := h1
    have h3' : Summable fun w => e₁ w w' := h3
    have h5 : cmp (u - blkOp T y L F' v) w' = ∑' w, (e₁ w w' - e₂ w w') := by
      rw [h3'.tsum_sub h1']
      exact congrArg₂ (fun a b : T.HH (Fin n') => a - b) h4 h2
    obtain ⟨h6, h7⟩ := hQs w'
    have h8 : Summable fun w => ‖e₁ w w' - e₂ w w'‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => hentry w w') (h6.mul_left lam)
    rw [h5, h7, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm h8).trans (h8.tsum_le_tsum (fun w => hentry w w') (h6.mul_left lam))
  have hQn : ‖Q pv‖ ≤ Bt * (3 * q) := (Q.le_opNorm pv).trans (mul_le_mul hQ hpvn' (norm_nonneg _) hBt0)
  have hfin : ‖u - blkOp T y L F' v‖ ≤ lam * ‖Q pv‖ := fam_norm_le (by positivity) fun t => by
    calc ∑ w' ∈ t, ‖cmp (u - blkOp T y L F' v) w'‖ ^ 2 ≤ ∑ w' ∈ t, lam ^ 2 * ‖Q pv w'‖ ^ 2 := Finset.sum_le_sum fun w' _ => by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hcomp w') 2
      _ = lam ^ 2 * ∑ w' ∈ t, ‖Q pv w'‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ lam ^ 2 * ‖Q pv‖ ^ 2 := mul_le_mul_of_nonneg_left (fam_sum_sq_le (Q pv) t) (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  refine hfin.trans ((mul_le_mul_of_nonneg_left hQn hlam0).trans (le_of_eq ?_))
  have hpg : L ^ (-((N : ℝ) + P.δ * ((M + 1 : ℕ) + d))) * g = L ^ (-(N : ℝ)) := by
    rw [hg, ← Real.rpow_add hLp]; congr 1; ring
  rw [hlam, hBt, ← hpg]
  ring

end families

end IsingCompleteness.Merge
