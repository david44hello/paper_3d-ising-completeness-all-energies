-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainDir
public import IsingCompleteness.Velocity.ChainRelabelState
public import IsingCompleteness.Velocity.ChainRelabelEnergy
public import IsingCompleteness.Velocity.ChainRelabelGrid

/-!
# The chain rule: products of outgoing states

The product of the outgoing states of the factors is, at late times, the value of a relabelling symbol on the product of the particles, and such products are dense.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-! ### The relabelling symbol -/

section glue
variable {Z : Cut} {P : CalcParam} {c C : ℝ} {k N : ℕ} {K D : Fin N → Set (ℝ × ℝ)} {μ R ε : ℝ} {g g' : Fin N → Graf.V2 → ℝ}

open Classical in
/-- The functions of the relabelling symbol. -/
noncomputable def relabFun (β : Fin N → Fin k) (g' : Fin N → Graf.V2 → ℝ) (j : Fin N) (i : Fin k) : Graf.V2 → ℝ := if β j = i then g' j else fun _ => 0

lemma relabFun_ne {β : Fin N → Fin k} {j : Fin N} {i : Fin k} {x : Graf.V2} (h : relabFun β g' j i x ≠ 0) : β j = i ∧ g' j x ≠ 0 := by
  unfold relabFun at h
  by_cases h1 : β j = i
  · rw [if_pos h1] at h; exact ⟨h1, h⟩
  · rw [if_neg h1] at h; exact absurd rfl h

lemma relabFun_self (β : Fin N → Fin k) (j : Fin N) (x : Graf.V2) : relabFun β g' j (β j) x = g' j x := by
  unfold relabFun; rw [if_pos rfl]

lemma relabFun_bumps (hS : Shell K D μ R g g') (β : Fin N → Fin k) : Bumps R μ (relabFun β g') := by
  have h1 : ∀ j i, ContDiff ℝ (⊤ : ℕ∞) (relabFun β g' j i) := fun j i => by
    unfold relabFun
    split_ifs
    · exact (hS.smooth j).2
    · exact contDiff_const
  have h2 : ∀ j i x, 0 ≤ relabFun β g' j i x := fun j i x => by
    unfold relabFun
    split_ifs
    · exact (hS.mem j x).2.2.1
    · exact le_rfl
  have h3 : ∀ j i x, relabFun β g' j i x ≤ 1 := fun j i x => by
    unfold relabFun
    split_ifs
    · exact (hS.mem j x).2.2.2
    · exact zero_le_one
  have h4 : ∀ j i j' i' x x', relabFun β g' j i x ≠ 0 → relabFun β g' j' i' x' ≠ 0 → (j, i) ≠ (j', i') → μ ≤ ‖x - x'‖ := fun j i j' i' x x' h h' hne => by
    obtain ⟨e1, e2⟩ := relabFun_ne h
    obtain ⟨e3, e4⟩ := relabFun_ne h'
    refine hS.sep j j' x x' (fun e => hne ?_) e2 e4
    subst e
    rw [← e1, ← e3]
  -- this covers `Bumps` with the bounds `0 ≤ h ≤ 1` and with the bound `|h| ≤ 1`
  constructor <;> first
    | exact h1
    | exact h2
    | exact h3
    | exact h4
    | exact fun j _ x h => hS.bdd j x (relabFun_ne h).2
    | exact fun j i x => abs_le.2 ⟨by linarith [h2 j i x], h3 j i x⟩

/-- **The values of the relabelling symbol** near the velocities that occur. -/
lemma relab_value (hS : Shell K D μ R g g') (hf : CutFits Z P c C) (hε : 0 < ε) (hμ : 32 * (C * ε) ≤ μ) {β : Fin N → Fin k} (hβ : Function.Surjective β) (w : (Idx.single (Fin N)).W) (z : (Idx.single (Fin k)).W) (n : ℕ) (o : Fin n → Fin N) (u : Fin n → Fin k) (l : Fin n → Pt)
    (hl : Room P.m P.Y (1 / 6) l) (hnear : ∀ c, ∃ w ∈ K (o c), dist (toPlane (l c).2.2) w ≤ μ / 2) :
    Z.glue P.m P.Y ε (relabFun β g') w z n o u l = if u = β ∘ o ∧ Function.Surjective o then 1 else 0 := by
  have hμ0 := hS.μ_pos
  have hC : 0 < C * ε := mul_pos (zero_lt_one.trans_le hf.C_ge) hε
  -- the functions are one near the points
  have h1 : ∀ i, g (o i) (l i).2.2 = 1 := fun i => by
    obtain ⟨w, hw, hd⟩ := hnear i
    have e1 : toPlane (!₂[w.1, w.2] : Graf.V2) = w := rfl
    refine hS.inner (o i) _ (!₂[w.1, w.2]) (by rw [e1]; exact hw) ?_
    have h2 := norm_le_dist (l i).2.2 (!₂[w.1, w.2]) (s := μ / 2) (by rw [e1]; exact hd)
    linarith
  have h2 : ∀ i y, ‖(l i).2.2 - y‖ ≤ C * ε → g' (o i) y = 1 := fun i y hy =>
    hS.outer (o i) y (l i).2.2 (by rw [h1 i]; exact one_ne_zero) (by rw [norm_sub_rev]; linarith)
  have h3 : ∀ i, g' (o i) (l i).2.2 = 1 := fun i => h2 i _ (by rw [sub_self, norm_zero]; exact hC.le)
  by_cases h : u = β ∘ o ∧ Function.Surjective o
  · obtain ⟨rfl, ho⟩ := h
    rw [if_pos ⟨rfl, ho⟩, glue_apply, if_pos ⟨hl, ho, hβ.comp ho⟩, glueR_eq_one hf hε hl (fun i j hij => ?_) fun i y hy => ?_, Complex.ofReal_one]
    · have h4 : o i = o j := by
        by_contra hne
        have h5 := hS.sep (o i) (o j) _ _ hne (by rw [h3 i]; exact one_ne_zero) (by rw [h3 j]; exact one_ne_zero)
        linarith
      exact ⟨h4, congrArg β h4⟩
    · change relabFun β g' (o i) (β (o i)) y = 1
      rw [relabFun_self]
      exact h2 i y hy
  · rw [if_neg h]
    by_contra h0
    obtain ⟨-, h4, -, y, hy⟩ := glue_ne hf hε h0
    exact h ⟨funext fun i => ((relabFun_ne (hy i).2).1).symm, h4⟩

end glue

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- (c) **The product of outgoing states**: the factor `i` gets the particles `j` with `(e.symm j).1 = i`. The product of the outgoing states of the factors is, at late times, the value of a relabelling symbol. -/
theorem relabel_out (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {F : BosonFock T.particles} {W : F.space →ₗᵢ[ℂ] T.H} (hW : ScalingLimit.IsScattering F atTop W)
    {k N : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) (e : (Σ i, Fin (n i)) ≃ Fin N) (x : Fin N → T.particles) {K D : Fin N → Set (ℝ × ℝ)} (hv : ∀ j, T.VelocityIn (x j) (K j)) {μ R : ℝ} {g g' : Fin N → Graf.V2 → ℝ} (hS : Shell K D μ R g g')
    {Z : Cut} {P : CalcParam} {c C : ℝ} (hm : P.m = T.m) (hZ : CutFits Z P c C) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hε₂ : 8 * P.ε₂ ≤ c * ε) (hμ : 32 * (C * ε) ≤ μ) (hE : EnergiesIn (T.stepH (Fin N)) (Set.Iic (P.Y / 8)) (HT.tp fun j => (x j : T.H))) :
    Tendsto (fun t => ‖opV (𝒦 P hm) (Z.glue P.m P.Y ε fun j i => if (e.symm j).1 = i then g' j else fun _ => 0) t (ev T (HT.tp fun j => (x j : T.H)) t) - ev T (HT.tp fun i => W (F.prod (n i) fun j => x (e ⟨i, j⟩))) t‖) atTop (nhds 0) := by
  classical
  set β : Fin N → Fin k := fun j => (e.symm j).1 with hβdef
  have hβ : Function.Surjective β := fun i => ⟨e ⟨i, ⟨0, hn i⟩⟩, by rw [hβdef]; simp only [Equiv.symm_apply_apply]⟩
  have hG : (fun j i => if (e.symm j).1 = i then g' j else fun _ => 0) = relabFun β g' := by
    funext j i
    unfold relabFun
    by_cases h : β j = i
    · rw [if_pos h]
    · rw [if_neg h]
  rw [hG]
  have hm0 := T.m_pos
  -- a vanishing factor
  by_cases hx0 : ∃ j, (x j : T.H) = 0
  · obtain ⟨j, hj⟩ := hx0
    have e1 : (HT.tp fun j => (x j : T.H) : T.HH (Fin N)) = 0 := by
      rw [← norm_eq_zero, HT.norm_tp]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, norm_zero])
    have e2 : (HT.tp fun i => W (F.prod (n i) fun j => x (e ⟨i, j⟩)) : T.HH (Fin k)) = 0 := by
      rw [← norm_eq_zero, HT.norm_tp]
      refine Finset.prod_eq_zero (Finset.mem_univ (e.symm j).1) ?_
      rw [(F.prod (n (e.symm j).1)).map_coord_zero (e.symm j).2 (by
        refine Subtype.ext ?_
        change ((x (e (e.symm j)) : T.particles) : T.H) = 0
        rw [Equiv.apply_symm_apply]; exact hj), map_zero, norm_zero]
    have e3 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℝ), ev T (0 : T.HH ι) t = 0 := fun ι _ _ t => by rw [ev, map_zero, map_zero]
    rw [e1, e2]
    simp only [e3, map_zero, sub_zero, norm_zero]
    exact tendsto_const_nhds
  push Not at hx0
  have hvac : ∀ j, ⟪T.vac, (x j : T.H)⟫_ℂ = 0 := fun j => particles_vac (x j).2
  obtain ⟨y, hy, hyP⟩ := exists_bounds hE hx0 hvac fun j => (hv j).2.2
  have hY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
  -- the symbol
  have hcε : 0 < c * ε := mul_pos hZ.c_pos hε
  have hε₀ := P.ε₀_small
  have hε₀' := P.ε₀_pos
  have hcC : c * ε ≤ C * ε := mul_le_mul_of_nonneg_right (hZ.c_le.trans hZ.C_ge) hε.le
  obtain ⟨M, hM⟩ := glue_isSym hZ hε hε1 (relabFun_bumps hS β) (by linarith) (by linarith)
  have hb : ∀ j, Bornology.IsBounded (D j) := fun j => (hS.region j).2.1
  obtain ⟨d, hd0, hd⟩ := exists_dist hb hS.disjoint
  have r1 := relabel_particles 𝒦 hβ h𝒦 hIn hω hm (fun t ht => isSym_scaled hM ht) (fun j => ⟨(hS.region j).1, (hS.region j).2.1⟩) hd0 hd (fun j => ⟨(hv j).1, (hS.region j).2.2⟩) (half_pos hS.μ_pos) (relab_value hS hZ hε hμ hβ () ())
    (fun j => (hy j).1) (by linarith) (fun j => (x j).2) (fun j => (hv j).2.1) fun j => (hy j).2
  -- the localized approximations
  have hA0 : Adapted T D K fun j => (x j : T.H) := ⟨fun j => (x j).2, hS.region, hS.disjoint, hv⟩
  obtain ⟨A, hA⟩ := exists_localizes hIn hA0
  have r2 := product_nearB Em e hIn hω hb hd0 hd hA
  rw [← hβdef] at r2
  have hloc : ∀ i, T.Localizes atTop (fun j => D (e ⟨i, j⟩)) (fun j => ((x (e ⟨i, j⟩) : T.particles) : T.H)) fun t j => A t (e ⟨i, j⟩) := fun i => by
    obtain ⟨h₀, hover⟩ := hA.over
    obtain ⟨C', hmom⟩ := hA.moment
    exact ⟨⟨h₀, hover.mono fun t ht j => ht _⟩, ⟨C', hmom.mono fun t ht j => ht _⟩, fun j => hA.approx _⟩
  have hinj : ∀ i (j j' : Fin (n i)), j ≠ j' → e ⟨i, j⟩ ≠ e ⟨i, j'⟩ := fun i j j' hne h => hne (by
    have h1 := e.injective h
    exact eq_of_heq (Sigma.mk.inj h1).2)
  have r3 : ∀ i, Tendsto (fun t => T.U (0, 0, t) (T.vecOf (LocalFunctional.product fun j => A t (e ⟨i, j⟩)))) atTop (nhds (W (F.prod (n i) fun j => x (e ⟨i, j⟩)))) := fun i =>
    hW.limit (n i) (fun j => D (e ⟨i, j⟩)) (fun j => K (e ⟨i, j⟩)) (fun j => x (e ⟨i, j⟩)) (fun j => hS.region _) (fun j j' hne => hS.disjoint _ _ (hinj i j j' hne)) (fun j => hv _) _ (hloc i)
  have r4 : Tendsto (fun t => ‖(HT.tp fun i => T.U (0, 0, t) (T.vecOf (LocalFunctional.product fun j => A t (e ⟨i, j⟩))) : T.HH (Fin k)) - HT.tp fun i => W (F.prod (n i) fun j => x (e ⟨i, j⟩))‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ((HT.continuous_tp.tendsto _).comp (tendsto_pi_nhds.2 r3))
  -- the three steps
  have r5 := (r1.add r2).add r4
  rw [add_zero, add_zero] at r5
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) r5
  set w : T.HH (Fin k) := HT.tp fun i => W (F.prod (n i) fun j => x (e ⟨i, j⟩)) with hw
  set v : T.HH (Fin N) := HT.tp fun j => (x j : T.H) with hvdef
  set a : T.HH (Fin k) := HT.tp fun i => T.vecOf (LocalFunctional.product fun j => A t (e ⟨i, j⟩)) with ha
  have q1 : symOpB (𝒦 P hm) (Z.glue P.m P.Y ε (relabFun β g')) t (T.evol t v) = Em.emb (Fin k) (T.comp1 (opV (𝒦 P hm) (Z.glue P.m P.Y ε (relabFun β g')) t (ev T v t))) := by
    rw [symOpB_apply]
    have h1 : ev T v t = oneFam (T.evol t v) := evolF_single t v
    rw [h1]; rfl
  have q2 : (HT.tp fun j => T.U (0, 0, -t) (x j : T.H) : T.HH (Fin N)) = T.evol t v := by rw [hvdef, ScalingLimit.evol, HT.map_tp]
  have q3 : ‖(HT.tp fun i => T.U (0, 0, t) (T.vecOf (LocalFunctional.product fun j => A t (e ⟨i, j⟩))) : T.HH (Fin k)) - w‖ = ‖Em.emb (Fin k) a - Em.emb (Fin k) (T.evol t w)‖ := by
    have h1 : (HT.tp fun i => T.U (0, 0, t) (T.vecOf (LocalFunctional.product fun j => A t (e ⟨i, j⟩))) : T.HH (Fin k)) = T.evol (-t) a := by
      rw [ha, ScalingLimit.evol, HT.map_tp, neg_neg]
    have h2 : a = T.evol t (T.evol (-t) a) := by
      rw [ha, ScalingLimit.evol, ScalingLimit.evol, HT.map_tp, HT.map_tp]
      congr 1
      funext i
      rw [neg_neg, ← T.U_add]
      have h3 : ((0, 0, -t) : Vec3) + (0, 0, t) = 0 := by ext <;> simp
      rw [h3, T.U_zero]; rfl
    rw [h1]
    conv_rhs => rw [h2]
    rw [← map_sub, LinearIsometry.norm_map, ← map_sub, norm_evol]
  have q4 : ‖opV (𝒦 P hm) (Z.glue P.m P.Y ε (relabFun β g')) t (ev T v t) - ev T w t‖ = ‖symOpB (𝒦 P hm) (Z.glue P.m P.Y ε (relabFun β g')) t (T.evol t v) - Em.emb (Fin k) (T.evol t w)‖ := by
    rw [q1, ← ev_apply w t, ← map_sub, LinearIsometry.norm_map, norm_single]; rfl
  rw [q4, q3, q2]
  set J := S.Kread ω β (timeReg D d t) (Em.emb (Fin N) (T.evol t v))
  set s := symOpB (𝒦 P hm) (Z.glue P.m P.Y ε (relabFun β g')) t (T.evol t v)
  refine (norm_sub_le_norm_sub_add_norm_sub s J _).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl ((norm_sub_le_norm_sub_add_norm_sub J (Em.emb (Fin k) a) _).trans (add_le_add (norm_sub_rev _ _).le le_rfl))

/-- (c) **The products of outgoing states are dense** among the vectors whose factors have energies at most `y₂`. The radius `r` of the discs avoids the velocities. -/
theorem nice_dense {F : BosonFock T.particles} {W : F.space →ₗᵢ[ℂ] T.H} (hW : ScalingLimit.IsScattering F atTop W) {y y₂ : ℝ} (hy : T.m ≤ y) (hy₂ : y₂ ≤ y) (hind : ∀ v, T.spec v {k | y₂ < k.2.2} = 0 → ∃ f, W f = v)
    {k : ℕ} {v : T.HH (Fin k)} {B : T.H →L[ℂ] T.H} (hB : ∀ x, T.spec (B x) {k | y₂ < k.2.2} = 0) (hB0 : ∀ x, ⟪T.vac, B x⟫_ℂ = 0) (hv : HT.map (fun _ : Fin k => B) v = v) (d : Fin k → ℝ × ℝ) {r₁ r₂ : ℝ} (hr : r₁ < r₂) {e : ℝ} (he : 0 < e) :
    ∃ r ∈ Set.Ioo r₁ r₂, ∃ (M : ℕ) (a : Fin M → ℂ) (X : Fin M → Nice T (fun i => Metric.ball (d i) r) y ⌊y / T.m⌋₊), ‖v - ∑ s, a s • (X s).vec F W‖ ≤ e := by
  classical
  let V : ℝ → Submodule ℂ (T.HH (Fin k)) := fun r => (Submodule.span ℂ (Set.range fun X : Nice T (fun i => Metric.ball (d i) r) y ⌊y / T.m⌋₊ => X.vec F W)).topologicalClosure
  let G : Set T.H := lowProds F W y ⌊y / T.m⌋₊
  let TG : Set (T.HH (Fin k)) := {w | ∃ g : Fin k → T.H, (∀ i, g i ∈ G) ∧ w = HT.tp g}
  -- finitely many products of scattering states
  have h1 : v ∈ (Submodule.span ℂ TG).topologicalClosure := tensor_dense (fun x => low_dense hW hy₂ (hB0 x) (hB x) (hind _ (hB x))) hv
  obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.1 h1 (e / 2) (half_pos he)
  obtain ⟨T₀, hT₀, hwT⟩ := Submodule.mem_span_finite_of_mem_span hw
  -- every one of them is a limit of sums of the wanted form, for all radii but countably many
  have h2 : ∀ τ : T.HH (Fin k), ∃ C : Set ℝ, C.Countable ∧ (τ ∈ TG → ∀ r ∉ C, τ ∈ V r) := fun τ => by
    by_cases hτ : τ ∈ TG
    · obtain ⟨g, hg, rfl⟩ := hτ
      choose n x h0 hN hμ hE hgx using hg
      let e' : (Σ i, Fin (n i)) ≃ Fin (Fintype.card (Σ i, Fin (n i))) := Fintype.equivFin _
      let z : Fin (Fintype.card (Σ i, Fin (n i))) → T.particles := fun p => x (e'.symm p).1 (e'.symm p).2
      obtain ⟨C, hC, hCr⟩ := rim_countable (fun p => (z p : T.H)) fun p => d (e'.symm p).1
      refine ⟨C, hC, fun _ r hr => ?_⟩
      have h3 := nice_mem F W e' (d := d) (r := r) h0 hN z (fun p => hμ _ _) (fun p => hE _ _) (hCr r hr)
      have h4 : outProd F W e' z = HT.tp g := by
        rw [outProd_apply]
        congr 1
        funext i
        rw [hgx i]
        congr 2
        funext j
        have h5 : ∀ q : Σ i, Fin (n i), q = ⟨i, j⟩ → x q.1 q.2 = x i j := by rintro _ rfl; rfl
        exact h5 _ (Equiv.symm_apply_apply e' ⟨i, j⟩)
      rw [h4] at h3
      exact h3
    · exact ⟨∅, Set.countable_empty, fun h => absurd h hτ⟩
  choose C hC hCV using h2
  have h3 : (⋃ τ ∈ (T₀ : Set (T.HH (Fin k))), C τ).Countable := T₀.countable_toSet.biUnion fun τ _ => hC τ
  obtain ⟨r, hr, hrC⟩ := (h3.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.2 hr)
  have h4 : w ∈ V r := by
    refine (Submodule.span_le.2 fun τ hτ => ?_ : Submodule.span ℂ (T₀ : Set (T.HH (Fin k))) ≤ V r) hwT
    exact hCV τ (hT₀ hτ) r fun h => hrC (Set.mem_iUnion₂.2 ⟨τ, hτ, h⟩)
  obtain ⟨w', hw', hww⟩ := Metric.mem_closure_iff.1 h4 (e / 2) (half_pos he)
  obtain ⟨M, a, X, hX⟩ := Submodule.mem_span_set'.1 hw'
  choose Y hY using fun s => (X s).2
  refine ⟨r, hr, M, a, Y, ?_⟩
  have h5 : ∑ s, a s • (Y s).vec F W = w' := by
    rw [← hX]
    exact Finset.sum_congr rfl fun s _ => congrArg (a s • ·) (hY s)
  rw [h5, ← dist_eq_norm]
  exact (dist_triangle v w w').trans (by linarith)

end

end IsingCompleteness.VelMain
