-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainSym

/-!
# Relabelling symbols, and the outgoing states as limits of glued symbols

1. The symbol of the functions `if β i = j then g i else 0` only allows the target label `β i` for the source label `i`. Its product with a symbol that is one (or zero) on the support is the glued symbol of `g` without target labels (or zero).
2. `out_glue`: the glued symbol of functions around the velocities of the particles gives the outgoing state.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section graph
variable {Z : Cut} {P : CalcParam} {c C ε : ℝ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}

/-- The functions of the relabelling by `β`. -/
def gr (β : ι → κ) (g : ι → Graf.V2 → ℝ) : ι → κ → Graf.V2 → ℝ := fun i j => if β i = j then g i else fun _ => 0

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
lemma gr_ne {β : ι → κ} {g : ι → Graf.V2 → ℝ} {i : ι} {j : κ} {x : Graf.V2} (h : gr β g i j x ≠ 0) : β i = j ∧ g i x ≠ 0 := by
  unfold gr at h
  by_cases h1 : β i = j
  · rw [ite_eq_left h1] at h; exact ⟨h1, h⟩
  · rw [ite_eq_right h1] at h; exact absurd rfl h

lemma glueR_graph (β : ι → κ) (g : ι → Graf.V2 → ℝ) (o : Fin n → ι) (l : Fin n → Pt) : glueR Z ε (gr β g) o (β ∘ o) l = glueR Z ε (fun i (_ : Unit) => g i) o (fun _ => ()) l := by
  unfold glueR
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun D hD => ?_
  obtain ⟨x, hx⟩ := a.nonempty_of_mem_parts hD
  by_cases h : ∀ c ∈ D, o c = o x
  · rw [lab_eq ⟨x, hx⟩ (i := o x) (j := β (o x)) fun c hc => ⟨h c hc, by simp only [Function.comp, h c hc]⟩, lab_eq ⟨x, hx⟩ (i := o x) (j := ()) fun c hc => ⟨h c hc, rfl⟩]
    unfold gr
    rw [ite_eq_left rfl]
  · have h1 : ∀ {κ' : Type} [Fintype κ'] [DecidableEq κ'] (h' : ι → κ' → Graf.V2 → ℝ) (t : Fin n → κ'), lab h' o t l D = 0 := fun h' t => by
      by_contra h0
      obtain ⟨i, j, h2, -⟩ := lab_ne h0
      exact h fun c hc => (h2 c hc).1.trans (h2 x hx).1.symm
    rw [h1, h1]

/-- **The product with a relabelling symbol.** `Φ` is one on the support. -/
lemma graph_comp_one (hf : CutFits Z P c C) (hε : 0 < ε) {β : ι → κ} (hβ : Function.Surjective β) (g : ι → Graf.V2 → ℝ) (Φ : Sym (Idx.single κ) (Idx.single Unit))
    (h : ∀ z n (o : Fin n → ι) (t : Fin n → Unit) l, Room P.m P.Y (1 / 6) l → Function.Surjective o → glueR Z ε (fun i (_ : Unit) => g i) o (fun _ => ()) l ≠ 0 → Function.Surjective t → Φ () z n (β ∘ o) t l = 1)
    (hocc : ∀ z n (a : Fin n → κ) (t : Fin n → Unit) l, Φ () z n a t l ≠ 0 → Function.Surjective t) :
    Φ.comp (Z.glue P.m P.Y ε (gr β g)) = Z.glue P.m P.Y ε fun i (_ : Unit) => g i := by
  classical
  funext w z n o t l
  refine (comp_single _ _ w z o t l).trans (Eq.trans ?_ (glue_apply P.m P.Y ε (fun i (_ : Unit) => g i) w z o t l).symm)
  have hne : ∀ a : Fin n → κ, a ≠ β ∘ o → Φ () z n a t l * Z.glue P.m P.Y ε (gr β g) w () n o a l = 0 := fun a ha => by
    by_contra h0
    obtain ⟨-, -, -, y, hy⟩ := glue_ne hf hε (right_ne_zero_of_mul h0)
    exact ha (funext fun i => (gr_ne (hy i).2).1.symm)
  refine (Fintype.sum_eq_single (β ∘ o) hne).trans ?_
  have e1 := glue_apply (Z := Z) P.m P.Y ε (gr β g) w () o (β ∘ o) l
  have hu : t = fun _ => () := funext fun _ => rfl
  by_cases h1 : Room P.m P.Y (1 / 6) l ∧ Function.Surjective o ∧ Function.Surjective t
  · obtain ⟨hl, ho, ht⟩ := h1
    have e2 : Z.glue P.m P.Y ε (gr β g) w () n o (β ∘ o) l = ((glueR Z ε (fun i (_ : Unit) => g i) o (fun _ => ()) l : ℝ) : ℂ) := by
      exact e1.trans ((ite_eq_left ⟨hl, ho, hβ.comp ho⟩).trans (congrArg Complex.ofReal (glueR_graph β g o l)))
    refine Eq.trans ?_ (ite_eq_left ⟨hl, ho, ht⟩).symm
    by_cases h0 : glueR Z ε (fun i (_ : Unit) => g i) o (fun _ => ()) l = 0
    · refine (congrArg (Φ () z n (β ∘ o) t l * ·) e2).trans ?_
      rw [hu, h0, Complex.ofReal_zero, mul_zero]
    · refine (congrArg₂ (· * ·) (h z n o t l hl ho h0 ht) e2).trans ?_
      rw [hu, one_mul]
  · refine Eq.trans ?_ (ite_eq_right h1).symm
    by_contra h0
    obtain ⟨hl, ho, -, -⟩ := glue_ne hf hε (right_ne_zero_of_mul h0)
    exact h1 ⟨hl, ho, hocc _ _ _ _ _ (left_ne_zero_of_mul h0)⟩

/-- `Φ` is zero on the support. -/
lemma graph_comp_zero (hf : CutFits Z P c C) (hε : 0 < ε) (β : ι → κ) (g : ι → Graf.V2 → ℝ) (Φ : Sym (Idx.single κ) (Idx.single Unit))
    (h : ∀ z n (o : Fin n → ι) (t : Fin n → Unit) l (y : Fin n → Graf.V2), Room P.m P.Y (1 / 6) l → Function.Surjective o → (∀ i, ‖(l i).2.2 - y i‖ ≤ C * ε ∧ g (o i) (y i) ≠ 0) → Φ () z n (β ∘ o) t l = 0) :
    ∀ w z n o t l, Φ.comp (Z.glue P.m P.Y ε (gr β g)) w z n o t l = 0 := by
  intro w z n o t l
  refine (comp_single _ _ w z o t l).trans (Finset.sum_eq_zero fun a _ => ?_)
  by_contra h0
  obtain ⟨hl, ho, -, y, hy⟩ := glue_ne hf hε (right_ne_zero_of_mul h0)
  have ha : a = β ∘ o := funext fun i => (gr_ne (hy i).2).1.symm
  refine left_ne_zero_of_mul h0 ?_
  rw [ha]
  exact h z n o t l y hl ho fun i => ⟨(hy i).1, (gr_ne (hy i).2).2⟩

/-- The functions of a relabelling are bumps if the given functions have separated supports. -/
lemma gr_bumps {R s : ℝ} (β : ι → κ) {g : ι → Graf.V2 → ℝ} (hb : Bumps R s fun i (_ : Unit) => g i) : Bumps R s (gr β g) := by
  refine ⟨fun i j => ?_, fun i j x => ?_, fun i j x hx => hb.bdd i () x (gr_ne hx).2, fun i j i' j' x x' hx hx' hne => hb.sep i () i' () x x' (gr_ne hx).2 (gr_ne hx').2 fun e => ?_⟩
  · unfold gr
    split_ifs
    · exact hb.smooth i ()
    · exact contDiff_const
  · unfold gr
    split_ifs
    · exact hb.le_one i () x
    · rw [abs_zero]; exact zero_le_one
  · have e1 : i = i' := congrArg Prod.fst e
    refine hne ?_
    rw [← (gr_ne hx).1, ← (gr_ne hx').1, e1]

end graph

/-! ### Shells -/

section shell
variable {N : ℕ} {K D : Fin N → Set (ℝ × ℝ)} {μ R : ℝ} {g g' : Fin N → Graf.V2 → ℝ}

lemma Shell.bumps (h : Shell K D μ R g g') : Bumps R μ fun j (_ : Unit) => g' j :=
  ⟨fun j _ => (h.smooth j).2, fun j _ x => by rw [abs_of_nonneg (h.mem j x).2.2.1]; exact (h.mem j x).2.2.2, fun j _ x hx => h.bdd j x hx, fun i _ j _ x x' hx hx' hne => h.sep i j x x' (fun e => hne (by rw [e])) hx hx'⟩

/-- A vector of the plane with given coordinates. -/
lemma exists_toPlane (p : ℝ × ℝ) : ∃ x : Graf.V2, toPlane x = p := ⟨!₂[p.1, p.2], by simp [toPlane]⟩

end shell

/-! ### Outgoing states -/

section out
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

lemma adapted_of_shell {N : ℕ} {x : Fin N → T.particles} {K D : Fin N → Set (ℝ × ℝ)} (hv : ∀ j, T.VelocityIn (x j) (K j)) {μ R : ℝ} {g g' : Fin N → Graf.V2 → ℝ} (hS : Shell K D μ R g g') : Adapted T D K fun j => (x j : T.H) :=
  ⟨fun j => (x j).2, hS.region, hS.disjoint, hv⟩

/-- **The outgoing state** of the particles `x j` as the limit of the glued symbol of the functions `g' j`. -/
theorem out_glue (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {F : BosonFock T.particles} {W : F.space →ₗᵢ[ℂ] T.H} (hW : ScalingLimit.IsScattering F atTop W)
    {N : ℕ} (hN : 0 < N) (x : Fin N → T.particles) {K D : Fin N → Set (ℝ × ℝ)} (hv : ∀ j, T.VelocityIn (x j) (K j)) {μ R : ℝ} {g g' : Fin N → Graf.V2 → ℝ} (hS : Shell K D μ R g g')
    {Z : Cut} {P : CalcParam} {c C : ℝ} (hm : P.m = T.m) (hZ : CutFits Z P c C) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hε₂ : 8 * P.ε₂ ≤ c * ε) (hμ : 32 * (C * ε) ≤ μ) (hE : EnergiesIn (T.stepH (Fin N)) (Set.Iic (P.Y / 8)) (HT.tp fun j => (x j : T.H))) :
    Tendsto (fun t => ‖opV (𝒦 P hm) (Z.glue P.m P.Y ε fun j (_ : Unit) => g' j) t (ev T (HT.tp fun j => (x j : T.H)) t) - ev T (up T (W (F.prod N x))) t‖) atTop (nhds 0) := by
  have hC1 := hZ.C_ge
  have hCε : ε ≤ C * ε := le_mul_of_one_le_left hε.le hC1
  have hcε : c * ε ≤ ε := mul_le_of_le_one_left hε.le hZ.c_le
  have hp0 := P.ε₀_pos
  have hp2 := P.ε₀_small
  have hA := adapted_of_shell hv hS
  have hout : IsOut T D (fun j => (x j : T.H)) (W (F.prod N x)) := fun A hA' => hW.limit N D K x hS.region hS.disjoint hv A hA'
  obtain ⟨M, hM⟩ := glue_inS hZ hε hε1 hS.bumps hS.R_nonneg (by linarith) (by linarith)
  have h := out_formula 𝒦 h𝒦 hIn hω hN hA hout hm hZ {ε} (fun e he => by rw [Finset.mem_singleton.1 he]; exact ⟨hε, hε1, hε₂⟩) M (Z.glue P.m P.Y ε fun j (_ : Unit) => g' j) hM hE (fun j => Metric.thickening (μ / 4) (K j))
    (fun j => ⟨Metric.isOpen_thickening, Metric.self_subset_thickening (by linarith [hS.μ_pos]) _⟩) (fun o t l hl hx => ?_) fun k o t l h0 i => ?_
  · have h1 : ∀ t, ‖opV (𝒦 P hm) (Z.glue P.m P.Y ε fun j (_ : Unit) => g' j) t (ev T (HT.tp fun j => (x j : T.H)) t) - ev T (up T (W (F.prod N x))) t‖ =
        ‖T.evolF Idx.one (-t) (opV (𝒦 P hm) (Z.glue P.m P.Y ε fun j (_ : Unit) => g' j) t (ev T (HT.tp fun j => (x j : T.H)) t)) - T.toFam (W (F.prod N x))‖ := fun t => by
      have h2 : T.evolF Idx.one (-t) (ev T (up T (W (F.prod N x))) t) = T.toFam (W (F.prod N x)) := evolF_cancel (I := Idx.one) t (T.toFam (W (F.prod N x)))
      rw [← norm_evolF (T := T) (I := Idx.single Unit) (-t) (opV (𝒦 P hm) (Z.glue P.m P.Y ε fun j (_ : Unit) => g' j) t (ev T (HT.tp fun j => (x j : T.H)) t) - ev T (up T (W (F.prod N x))) t), map_sub]
      exact congrArg (fun v : T.Fam Idx.one => ‖T.evolF Idx.one (-t) (opV (𝒦 P hm) (Z.glue P.m P.Y ε fun j (_ : Unit) => g' j) t (ev T (HT.tp fun j => (x j : T.H)) t)) - v‖) h2
    simp only [h1]
    exact tendsto_iff_norm_sub_tendsto_zero.1 h
  · -- one point in each factor
    have hnear : ∀ i y, ‖(l i).2.2 - y‖ ≤ C * ε → g (o i) y = 1 := fun i y hy => by
      obtain ⟨p, hp, hxp⟩ := Metric.mem_thickening_iff.1 (hx i)
      obtain ⟨z, rfl⟩ := exists_toPlane p
      refine hS.inner (o i) y z hp ?_
      have h1 := norm_le_dist _ _ hxp.le
      have h2 : y - z = ((l i).2.2 - z) - ((l i).2.2 - y) := by abel
      rw [h2]
      exact (norm_sub_le _ _).trans (by linarith)
    have hself : ∀ i, g (o i) (l i).2.2 = 1 := fun i => hnear i _ (by rw [sub_self, norm_zero]; linarith)
    have hself' : ∀ i, g' (o i) (l i).2.2 = 1 := fun i => hS.outer (o i) _ _ (by rw [hself]; exact one_ne_zero) (by rw [sub_self, norm_zero]; exact hS.μ_pos.le)
    have hs : Function.Surjective fun _ : Fin N => () := fun _ => ⟨⟨0, hN⟩, rfl⟩
    have h1 : glueR Z ε (fun j (_ : Unit) => g' j) (o : Fin N → Fin N) (fun _ => ()) l = 1 := by
      refine glueR_eq_one hZ hε hl (fun i j hij => ⟨?_, rfl⟩) fun i y hy => hS.outer (o i) y y (by rw [hnear i y hy]; exact one_ne_zero) (by rw [sub_self, norm_zero]; exact hS.μ_pos.le)
      by_contra hne
      have h2 := hS.sep (o i) (o j) _ _ hne (by rw [hself' i]; exact one_ne_zero) (by rw [hself' j]; exact one_ne_zero)
      linarith [hS.μ_pos]
    classical
    refine (glue_apply P.m P.Y ε (fun j (_ : Unit) => g' j) () () (o : Fin N → Fin N) t l).trans ((ite_eq_left ⟨hl, o.surjective, hs⟩).trans ?_)
    rw [show t = fun _ => () from rfl, h1, Complex.ofReal_one]
  · obtain ⟨-, -, -, y, hy⟩ := glue_ne hZ hε h0
    exact hS.inside _ _ _ (hy i).2 ((hy i).1.trans (by linarith [hS.μ_pos]))

end out

end IsingCompleteness.VelMain
