-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic
public import IsingCompleteness.Defs.Cutoffs

/-!
# Clusters: polynomials in the transfer matrix, with the dependence on the Gevrey constant

The proof is the one of `Proofs/Filter.lean` with the constants followed: for the class `𝒢_A[a, b]` with `A ≥ 1` the error is `C A³ e^{-c √(N/A)} e^{-E}`
and the sum of the coefficients is at most `A³ C^{1+N}`, where `C` and `c` depend on `a` and `b` only.
-/

@[expose] public section

namespace IsingCompleteness
namespace Clus
open scoped BigOperators

open Real (exp sqrt pi cos sin log exp_pos exp_add exp_zero exp_nat_mul exp_le_exp one_le_exp
  add_one_le_exp two_pi_pos norm_eq_abs log_zero)
open Finset (range sum_congr sum_range_succ sum_range_succ' mul_sum sum_add_distrib mem_range
  sum_range_one Icc)

private lemma mL {a b c:ℝ} (h:b<= c) (h':0<= a):a*b<= a*c:=mul_le_mul_of_nonneg_left h h'
private lemma mR {a b c:ℝ} (h:b<= c) (h':0<= a):b*a<= c*a:=mul_le_mul_of_nonneg_right h h'
private structure Good (A a b:ℝ) (P:ℕ->ℝ->ℝ):Prop where
 der:∀ j x,HasDerivAt (P j) (P (j+1) x) x
 van:∀ j x,x ∉ Set.Icc a b->P j x=0
 bdd:∀ j x,|P j x|<=A^(j+1)*(j.factorial:ℝ)^2
noncomputable section
variable {A a b:ℝ} {P:ℕ->ℝ->ℝ}
private lemma good_of_gevrey {F:ℝ->ℝ} (hF:F∈Gevrey A a b) : Good A a b (fun j=>iteratedDeriv j F):=by
 obtain ⟨hs,ht,hb⟩:=hF
 have hd:∀ (j:ℕ) (x:ℝ), HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j+1) F x) x:=by
  intro j x
  have h1:Differentiable ℝ (iteratedDeriv j F) :=
   hs.differentiable_iteratedDeriv j (by exact_mod_cast ENat.coe_lt_top j)
  rw [iteratedDeriv_succ]
  exact (h1 x).hasDerivAt
 have hz:∀ (j:ℕ) (x:ℝ),x ∉ Set.Icc a b->iteratedDeriv j F x=0:=by
  intro j
  induction j with
  | zero =>
   intro x hx
   rw [iteratedDeriv_zero]
   by_contra hne
   exact hx (ht (subset_tsupport F (Function.mem_support.2 hne)))
  | succ j ih =>
   intro x hx
   have hev:∀ᶠ y in nhds x,iteratedDeriv j F y=(fun _=>(0:ℝ)) y :=
    Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx) (fun y hy=>ih y hy)
   exact (hd j x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hev)
 exact ⟨hd,hz,hb⟩
private def SB:ℕ->ℝ->(ℝ->ℝ)->Prop
 | 0,D,u=>Continuous u∧(∀ x,u (x+2*pi)=u x)∧∀ x,|u x|<=D
 | k+1,D,u=>(Continuous u∧∀ x,u (x+2*pi)=u x) ∧ ∃ v:ℝ->ℝ,(∀ x,HasDerivAt u (v x) x)∧SB k D v
private lemma sb_cont {k:ℕ} {D:ℝ} {u:ℝ->ℝ} (h:SB k D u):Continuous u:=by
 cases k
 ·obtain ⟨h1,_⟩:=h
  exact h1
 ·obtain ⟨⟨h1,_⟩,_⟩:=h
  exact h1
private def JJ (n:ℤ) (u:ℝ->ℝ):ℂ := (∫ x in (0:ℝ)..(2*pi),Complex.exp ((-(Complex.I*(n:ℂ)))*(x:ℂ))*((u x:ℝ):ℂ))
private lemma ibp (c:ℂ) (hc:Complex.exp (c*((((2*pi):ℝ):ℂ)))=1) {u v:ℝ->ℝ}
  (hu:∀ x,HasDerivAt u (v x) x) (hv:Continuous v) (hp:u (2*pi)=u 0) :
  (∫ x in (0:ℝ)..(2*pi),Complex.exp (c*(x:ℂ))*((v x:ℝ):ℂ))=-c*(∫ x in (0:ℝ)..(2*pi),Complex.exp (c*(x:ℂ))*((u x:ℝ):ℂ)):=by
 have h1:∀ x:ℝ,HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 x:=fun x=>by
  simpa using (hasDerivAt_id x).ofReal_comp
 have he:∀ x:ℝ,HasDerivAt (fun y:ℝ=>Complex.exp (c*(y:ℂ))) (Complex.exp (c*(x:ℂ))*(c*1)) x:=fun x=>((h1 x).const_mul c).cexp
 have hu':∀ x:ℝ,HasDerivAt (fun y:ℝ=>((((u y):ℝ):ℂ))) ((((v x):ℝ):ℂ)) x := fun x=>(hu x).ofReal_comp
 have hc1:Continuous (fun x:ℝ=>Complex.exp (c*(x:ℂ))*(c*1)) :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
 have hc2:Continuous (fun x:ℝ=>((((v x):ℝ):ℂ))):=Complex.continuous_ofReal.comp hv
 have key:(∫ x in (0:ℝ)..(2*pi),Complex.exp (c*(x:ℂ))*((v x:ℝ):ℂ))= Complex.exp (c*((((2*pi):ℝ):ℂ)))*((((u (2*pi)):ℝ):ℂ)) - Complex.exp (c*(((0:ℝ):ℂ)))*((((u 0):ℝ):ℂ)) -
    ∫ x in (0:ℝ)..(2*pi), (Complex.exp (c*(x:ℂ))*(c*1))*((((u x):ℝ):ℂ)) :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _=>he x) (fun x _=>hu' x)
   (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
 have h0:Complex.exp (c*(((0:ℝ):ℂ)))=1:=by simp
 have hI:(∫ x in (0:ℝ)..(2*pi), (Complex.exp (c*(x:ℂ))*(c*1))*((((u x):ℝ):ℂ))) = c*(∫ x in (0:ℝ)..(2*pi),Complex.exp (c*(x:ℂ))*((u x:ℝ):ℂ)):=by
  rw [<-intervalIntegral.integral_const_mul]
  congr 1
  funext x
  ring
 rw [key,hc,h0,hp,hI]
 ring
private lemma JJ_decay (n:ℤ) (k:ℕ):∀ {D:ℝ} {u:ℝ->ℝ},SB k D u -> ‖(n:ℂ)‖^k*‖JJ n u‖<=D*(2*pi):=by
 induction k with
 | zero =>
  rintro D u ⟨h1,h2,h3⟩
  rw [pow_zero,one_mul]
  have hb:∀ x∈Set.uIoc (0:ℝ) (2*pi), ‖Complex.exp (-(Complex.I*(n:ℂ))*(x:ℂ))*((((u x):ℝ):ℂ))‖<=D:=by
   intro x _
   have hn:‖Complex.exp (-(Complex.I*(n:ℂ))*(x:ℂ))‖=1:=by
    rw [Complex.norm_exp]
    simp
   rw [norm_mul,hn,one_mul,Complex.norm_real,norm_eq_abs]
   exact h3 x
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero,abs_of_pos two_pi_pos] at h
  exact h
 | succ k ih =>
  rintro D u ⟨⟨_,h2⟩,v,hv,hs⟩
  have hc:Complex.exp (-(Complex.I*(n:ℂ))*((((2*pi):ℝ):ℂ)))=1 := Complex.exp_eq_one_iff.2 ⟨-n,by push_cast; ring⟩
  have hp:u (2*pi)=u 0:=by
   have h:=h2 0
   rwa [zero_add] at h
  have hJ:JJ n v=-(-(Complex.I*(n:ℂ)))*JJ n u:=ibp _ hc hv (sb_cont hs) hp
  have hN:‖JJ n v‖=‖(n:ℂ)‖*‖JJ n u‖:=by
   rw [hJ,neg_neg,norm_mul,norm_mul,Complex.norm_I,one_mul]
  have h:=ih hs
  rw [hN] at h
  calc ‖(n:ℂ)‖^(k+1)*‖JJ n u‖=‖(n:ℂ)‖^k*(‖(n:ℂ)‖*‖JJ n u‖):=by ring
   _<=D*(2*pi):=h
private def xx (o:ℝ):ℝ:=(1+cos o)/2
private def hh (o:ℝ):ℝ:=-log (xx o)
private def tt (o:ℝ):ℝ:=sin o/(1+cos o)
private def uu (P:ℕ->ℝ->ℝ) (l j m:ℕ) (o:ℝ):ℝ := P j (hh o)*(exp ((l:ℝ)*(hh o)))*tt o^m
private def vv (P:ℕ->ℝ->ℝ) (l j m:ℕ) (o:ℝ):ℝ := 1*uu P l (j+1) (m+1) o +
  1*((m:ℝ)/2*uu P l j (m-1) o+((l:ℝ)+(m:ℝ)/2)*uu P l j (m+1) o)
private lemma xx_deriv (o:ℝ):HasDerivAt xx (-sin o/2) o := ((Real.hasDerivAt_cos o).const_add 1).div_const 2
private lemma hh_deriv {o:ℝ} (h0:1+cos o≠0):HasDerivAt hh (tt o) o:=by
 have hx:xx o≠0:=by
  unfold xx
  exact div_ne_zero h0 two_ne_zero
 have e:tt o=-(-sin o/2/xx o):=by
  have h2:xx o*2=1+cos o:=by unfold xx; ring
  unfold tt
  rw [<-h2,neg_div,neg_div,neg_neg,div_div,mul_comm]
 rw [e]
 exact ((xx_deriv o).log hx).neg
private lemma tt_deriv {o:ℝ} (h0:1+cos o≠0) : HasDerivAt tt ((1+tt o^2)/2) o:=by
 have h:=(Real.hasDerivAt_sin o).div ((Real.hasDerivAt_cos o).const_add 1) h0
 have e:(1+tt o^2)/2=(cos o*(1+cos o)-sin o*-sin o) / (1+cos o)^2:=by
  have hs:=Real.sin_sq_add_cos_sq o
  have h1:sin o^2/(1+cos o)^2*(1+cos o)^2=sin o^2 := div_mul_cancel₀ _ (pow_ne_zero 2 h0)
  unfold tt
  rw [div_pow,eq_div_iff (pow_ne_zero 2 h0)]
  linear_combination (1/2:ℝ)*h1-(1/2:ℝ)*hs
 rw [e]
 exact h
private lemma xpos {a o:ℝ} (ha:0 < a) (h:a<= hh o):0 < xx o:=by
 have h1:0<= xx o:=by unfold xx; linarith [Real.neg_one_le_cos o]
 rcases h1.eq_or_lt with h0 | h0
 ·unfold hh at h
  rw [<-h0,log_zero,neg_zero] at h
  linarith
 ·exact h0
private lemma ev_out {a b o:ℝ} (ha:0 < a) (h0:1+cos o=0) : ∀ᶠ y in nhds o,hh y ∉ Set.Icc a b:=by
 have hx:xx o < exp (-b):=by
  have:xx o=0:=by unfold xx; rw [h0,zero_div]
  rw [this]
  exact exp_pos _
 have hc:ContinuousAt xx o:=(xx_deriv o).continuousAt
 filter_upwards [hc.eventually_lt continuousAt_const hx] with y hy hmem
 have h1:log (xx y) < -b:=(Real.log_lt_iff_lt_exp (xpos ha hmem.1)).2 hy
 have h2:-log (xx y)<= b:=hmem.2
 linarith
private lemma uu_deriv (hP:Good A a b P) (ha:0 < a) (l j m:ℕ) (o:ℝ):HasDerivAt (uu P l j m) (vv P l j m o) o:=by
 by_cases h0:1+cos o=0
 ·have ev:=ev_out (b:=b) ha h0
  have hz:∀ i r:ℕ,uu P l i r o=0:=by
   intro i r
   unfold uu
   rw [hP.van _ _ ev.self_of_nhds,zero_mul,zero_mul]
  have hv:vv P l j m o=0:=by
   unfold vv
   rw [hz,hz,hz]
   ring
  rw [hv]
  refine (hasDerivAt_const o (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [ev] with y hy
  show uu P l j m y=0
  unfold uu
  rw [hP.van _ _ hy,zero_mul,zero_mul]
 ·have hd:=hh_deriv h0
  have h1:=(hP.der j (hh o)).comp o hd
  have h2:=(hd.const_mul (l:ℝ)).exp
  have h3:=(tt_deriv h0).pow m
  have h4:=(h1.mul h2).mul h3
  have e:(P (j+1) (hh o)*tt o*(exp ((l:ℝ)*(hh o))) + P j (hh o)*((exp ((l:ℝ)*(hh o)))*((l:ℝ)*tt o)))*tt o^m +
    P j (hh o)*(exp ((l:ℝ)*(hh o))) * ((m:ℝ)*tt o^(m-1)*((1+tt o^2)/2))=vv P l j m o:=by
   unfold vv uu
   rcases m with _ | m
   ·rw [Nat.cast_zero]
    ring
   ·rw [Nat.add_sub_cancel]
    ring
  exact h4.congr_deriv e
private lemma uu_cont (hP:Good A a b P) (ha:0 < a) (l j m:ℕ):Continuous (uu P l j m) :=
 continuous_iff_continuousAt.2 fun x=>(uu_deriv hP ha l j m x).continuousAt
private lemma uu_per (P:ℕ->ℝ->ℝ) (l j m:ℕ) (x:ℝ) : uu P l j m (x+2*pi)=uu P l j m x:=by
 unfold uu hh tt xx
 rw [Real.cos_add_two_pi,Real.sin_add_two_pi]
private lemma sb_lin (c d:ℝ) {k:ℕ}:∀ {D D' E:ℝ} {u w:ℝ->ℝ},SB k D u->SB k D' w->|c| *D+|d| *D'<=E ->
  SB k E (fun x=>c*u x+d*w x):=by
 induction k with
 | zero =>
  rintro D D' E u w ⟨h1,h2,h3⟩ ⟨g1,g2,g3⟩ h
  refine ⟨(continuous_const.mul h1).add (continuous_const.mul g1),fun x=>?_,fun x=>?_⟩
  ·show c*u (x+2*pi)+d*w (x+2*pi)=c*u x+d*w x
   rw [h2,g2]
  ·refine (abs_add_le (c*u x) (d*w x)).trans (le_trans ?_ h)
   rw [abs_mul,abs_mul]
   exact add_le_add (mL (h3 x) (abs_nonneg c)) (mL (g3 x) (abs_nonneg d))
 | succ k ih =>
  rintro D D' E u w ⟨⟨h1,h2⟩,v,h3,h4⟩ ⟨⟨g1,g2⟩,z,g3,g4⟩ h
  refine ⟨⟨(continuous_const.mul h1).add (continuous_const.mul g1),fun x=>?_⟩,fun x=>c*v x+d*z x,
   fun x=>((h3 x).const_mul c).add ((g3 x).const_mul d),ih h4 g4 h⟩
  show c*u (x+2*pi)+d*w (x+2*pi)=c*u x+d*w x
  rw [h2,g2]
private lemma tt_bound {b o:ℝ} (hb:0 < b) (hx:0 < xx o) (h:hh o <= b):|tt o| <= exp b:=by
 have hG:=exp_pos b
 have h1:exp (-b) <= xx o:=by
  rw [<-Real.exp_log hx]
  refine exp_le_exp.2 ?_
  have h2:-log (xx o) <= b:=h
  linarith
 have h3:exp b*exp (-b)=1:=by rw [<-exp_add,add_neg_cancel,exp_zero]
 have h4:1 <= exp b*xx o:=h3.symm.le.trans (mL h1 hG.le)
 have h5:xx o*2=1+cos o:=by unfold xx; ring
 have hc:0 < 1+cos o:=by linarith
 have h6:1 <= exp b*(1+cos o):=by rw [<-h5]; linarith
 refine abs_le_of_sq_le_sq ?_ hG.le
 unfold tt
 rw [div_pow,div_le_iff₀ (pow_pos hc 2),<-mul_pow]
 exact (Real.sin_sq_le_one o).trans (one_le_pow₀ h6)
private lemma uu_bound (hP:Good A a b P) (hA:1 <= A) (ha:0 < a)
  (hb:0 < b) (l:ℕ) {K j:ℕ} (m:ℕ) (hj:j <= K) (o:ℝ) :
  |uu P l j m o| <= A^(j+1)*((K:ℝ)^j)^2*(exp ((l:ℝ)*b))*exp b^m:=by
 have hA0:0 < A:=by linarith
 by_cases hm:hh o ∈ Set.Icc a b
 ·have hx:=xpos ha hm.1
  have hf:(j.factorial:ℝ) <= (K:ℝ)^j:=by
   exact_mod_cast (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left hj j)
  have h1:|P j (hh o)| <= A^(j+1)*((K:ℝ)^j)^2 :=(hP.bdd j _).trans (mL (pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2) (by positivity))
  have h2:(exp ((l:ℝ)*(hh o))) <= (exp ((l:ℝ)*b)):=exp_le_exp.2 (mL hm.2 (Nat.cast_nonneg l))
  have h3:|tt o|^m <= exp b^m:=pow_le_pow_left₀ (abs_nonneg _) (tt_bound hb hx hm.2) m
  unfold uu
  rw [abs_mul,abs_mul,abs_pow,abs_of_pos (exp_pos _)]
  exact mul_le_mul (mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)) h3 (by positivity) (by positivity)
 ·have h0:uu P l j m o=0:=by
   unfold uu
   rw [hP.van _ _ hm,zero_mul,zero_mul]
  rw [h0,abs_zero]
  positivity
private lemma sb_uu (hP:Good A a b P) (hA:1<=A) (ha:0 < a) (hb:0 < b) (l K:ℕ):∀ k j m:ℕ,j+k<=K->m+k<=K ->
  SB k (A^(j+k+1)*((K:ℝ)^j)^2*(exp ((l:ℝ)*b))*exp b^(m+k) * (3*(K:ℝ)^2+l)^k) (uu P l j m):=by
 have hA0:0 < A:=by linarith
 have hG1:1 <= exp b:=one_le_exp hb.le
 intro k
 induction k with
 | zero =>
  intro j m hj _
  refine ⟨uu_cont hP ha l j m,uu_per P l j m,fun x=>?_⟩
  rw [pow_zero,mul_one]
  exact uu_bound hP hA ha hb l m (by omega) x
 | succ k ih =>
  intro j m hj hm
  refine ⟨⟨uu_cont hP ha l j m,uu_per P l j m⟩,vv P l j m,uu_deriv hP ha l j m,?_⟩
  obtain ⟨T,hT⟩:∃ T:ℝ,T=A^(j+k+2)*((K:ℝ)^j)^2*(exp ((l:ℝ)*b))*exp b^(m+k+1) * (3*(K:ℝ)^2+l)^k:=⟨_,rfl⟩
  have hT0:0 <= T:=by rw [hT]; positivity
  have hle:∀ r:ℕ,r+k <= m+k+1->A^(j+k+1)*((K:ℝ)^j)^2*(exp ((l:ℝ)*b))*exp b^(r+k) * (3*(K:ℝ)^2+l)^k <= T:=by
   intro r hr
   have e1:A^(j+k+1) <= A^(j+k+2):=pow_le_pow_right₀ hA (by omega)
   have e2:exp b^(r+k) <= exp b^(m+k+1):=pow_le_pow_right₀ hG1 hr
   have e3:A^(j+k+1)*((K:ℝ)^j)^2*(exp ((l:ℝ)*b)) <= A^(j+k+2)*((K:ℝ)^j)^2*(exp ((l:ℝ)*b)) :=mR (mR e1 (by positivity)) (Real.exp_nonneg _)
   rw [hT]
   exact mR (mul_le_mul e3 e2 (by positivity) (by positivity)) (by positivity)
  refine sb_lin 1 1 (ih (j+1) (m+1) (by omega) (by omega)) (sb_lin ((m:ℝ)/2) ((l:ℝ)+(m:ℝ)/2)
   (ih j (m-1) (by omega) (by omega)) (ih j (m+1) (by omega) (by omega)) (le_refl _)) ?_
  have h1:A^(j+1+k+1)*((K:ℝ)^(j+1))^2*(exp ((l:ℝ)*b))*exp b^(m+1+k) * (3*(K:ℝ)^2+l)^k=T*(K:ℝ)^2:=by
   rw [hT]
   generalize (3*(K:ℝ)^2+(l:ℝ))^k=W
   ring
  have m0:0 <= (m:ℝ)/2:=by positivity
  have m1:0 <= (l:ℝ)+(m:ℝ)/2:=by positivity
  have h2:=mL (hle (m-1) (by omega)) m0
  have h3:=mL (hle (m+1) (by omega)) m1
  have e:A^(j+(k+1)+1)*((K:ℝ)^j)^2*(exp ((l:ℝ)*b))*exp b^(m+(k+1)) * (3*(K:ℝ)^2+l)^(k+1)=T*(3*(K:ℝ)^2+l):=by
   rw [hT,pow_succ (3*(K:ℝ)^2+(l:ℝ)) k]
   generalize (3*(K:ℝ)^2+(l:ℝ))^k=W
   ring
  have hmK:(m:ℝ) <= (K:ℝ)^2:=by
   exact_mod_cast (by omega:m <= K).trans (Nat.le_self_pow two_ne_zero K)
  have h6:(l:ℝ)+m+(K:ℝ)^2 <= 3*(K:ℝ)^2+l:=by linarith [sq_nonneg (K:ℝ)]
  have h7:=mL h6 hT0
  rw [e,h1,abs_one,abs_of_nonneg m0,abs_of_nonneg m1]
  linarith
private lemma num (S s:ℝ) (hs:0 < s) (hsS:s^2=S) (l n:ℕ):∃ K:ℕ,0 < (n:ℝ)^K ∧ (S*(3*(K:ℝ)^2+l))^K <=
   (n:ℝ)^K*exp ((l:ℝ)+1-sqrt n/(3*s)):=by
 have hS0:0 < S:=by rw [<-hsS]; positivity
 have hl0:(0:ℝ)<= l:=Nat.cast_nonneg l
 have hy:0<= sqrt n/(3*s):=by positivity
 have hK1:=Nat.floor_le hy
 have hK2:=Nat.lt_floor_add_one (sqrt n/(3*s))
 generalize ⌊sqrt n/(3*s)⌋₊=K at hK1 hK2
 rcases Nat.eq_zero_or_pos K with hK | hK
 ·refine ⟨0,by rw [pow_zero]; exact one_pos,?_⟩
  rw [pow_zero,pow_zero,one_mul]
  rw [hK,Nat.cast_zero] at hK2
  exact one_le_exp (by linarith)
 ·have hKr:(1:ℝ)<=K:=by exact_mod_cast hK
  have hK0:(0:ℝ) < K:=by linarith
  have h1:(K:ℝ)*(3*s)<= sqrt n:=(le_div_iff₀ (by positivity)).1 hK1
  have h2:((K:ℝ)*(3*s))^2<= n:=by
   have h:=pow_le_pow_left₀ (by positivity) h1 2
   rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at h
  have hn:(0:ℝ) < n:=lt_of_lt_of_le (by positivity) h2
  refine ⟨K,pow_pos hn K,?_⟩
  obtain ⟨r,hr⟩:∃ r:ℝ,r=(l:ℝ)/K:=⟨_,rfl⟩
  have hr0:0<= r:=by rw [hr]; positivity
  have hlr:(l:ℝ)=r*K:=by rw [hr,div_mul_cancel₀ _ hK0.ne']
  have b1:S*(3*(K:ℝ)^2)<= n/3:=by
   have e1:((K:ℝ)*(3*s))^2=9*(S*(K:ℝ)^2):=by rw [<-hsS]; ring
   rw [e1] at h2
   linarith
  have b2:S*(3*(K:ℝ)^2+l)<=S*(3*(K:ℝ)^2)*(r+1):=by
   have e1:0<=S*r*((K:ℝ)*(3*K-1)) := mul_nonneg (mul_nonneg hS0.le hr0) (mul_nonneg hK0.le (by linarith))
   rw [hlr]
   nlinarith
  have b3:=mR b1 (by linarith:(0:ℝ)<= r+1)
  have he:(1/3:ℝ)<= exp (-1):=by
   rw [Real.exp_neg,one_div]
   exact inv_anti₀ (exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have b4:(n:ℝ)/3*(r+1)<= n*exp (r-1):=by
   have e1:(r+1)*(1/3)<= exp r*exp (-1) := mul_le_mul (add_one_le_exp r) he (by norm_num) (exp_pos r).le
   have e2:=mL e1 hn.le
   rw [sub_eq_add_neg,exp_add]
   linarith
  have b5:S*(3*(K:ℝ)^2+l)<= n*exp (r-1):=b2.trans (b3.trans b4)
  have b6:=pow_le_pow_left₀ (by positivity) b5 K
  rw [mul_pow (n:ℝ),<-exp_nat_mul] at b6
  refine b6.trans (mL (exp_le_exp.2 ?_) (by positivity))
  have e3:(K:ℝ)*(r-1)=l-K:=by rw [hlr]; ring
  rw [e3]
  linarith
private lemma coeff_bound (hP:Good A a b P) (hA:1<=A)
  (ha:0 < a) (hb:0 < b) (l:ℕ) (n:ℤ) (m:ℕ) (hn:‖(n:ℂ)‖=m) :
  ‖JJ n (uu P l 0 0)‖<=2*pi*(A*(exp ((l:ℝ)*b)) * exp ((l:ℝ)+1-sqrt m/(3*sqrt (A*exp b)))):=by
 have hA0:0 < A:=by linarith
 have hG1:1<= exp b:=one_le_exp hb.le
 have hS:1<=A*exp b:=by nlinarith
 have hpi:=Real.pi_pos
 have hS0:0 < A*exp b:=by linarith
 obtain ⟨K,hpos,hK⟩:=num (A*exp b) (sqrt (A*exp b)) (Real.sqrt_pos.2 hS0) (Real.sq_sqrt hS0.le) l m
 have h1:=JJ_decay n K (sb_uu hP hA ha hb l K K 0 0 (by omega) (by omega))
 rw [hn] at h1
 refine le_of_mul_le_mul_left (h1.trans ?_) hpos
 have h2:=mL hK (by positivity:0<=2*pi*(A*(exp ((l:ℝ)*b))))
 refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
 ·rw [mul_pow (A*exp b)]
  generalize (3*(K:ℝ)^2+l)^K=W
  ring
 ·ring
private lemma fc1 {f:ℝ->ℝ} (hc:Continuous f) (hp:∀ x,f (x+2*pi)=f x) (w:ℕ->ℝ) (hw:Summable w)
  (hJ:∀ (n:ℤ) (m:ℕ),‖(n:ℂ)‖=m->‖JJ n f‖ <= 2*pi*w m) :
  ∃ c:ℤ->ℂ,(∀ n:ℤ,‖c n‖ <= w n.natAbs) ∧ ∀ o:ℝ,HasSum (fun n:ℤ=>c n*(Complex.exp (((n:ℝ)*o:ℝ)*Complex.I))) ((((f o):ℝ):ℂ)):=by
 haveI:Fact (0 < 2*pi):=⟨two_pi_pos⟩
 have hpi:((((2*pi):ℝ):ℂ)) ≠ 0:=Complex.ofReal_ne_zero.2 two_pi_pos.ne'
 have hP:Function.Periodic (fun x:ℝ=>((((f x):ℝ):ℂ))) (2*pi):=fun x=>congrArg Complex.ofReal (hp x)
 have hC:Continuous (hP.lift:(AddCircle (2*pi))->ℂ) :=continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hc)
 obtain ⟨F,hF⟩:∃ F:C((AddCircle (2*pi)),ℂ),∀ x:ℝ,F (x:(AddCircle (2*pi)))=((((f x):ℝ):ℂ)) :=⟨⟨hP.lift,hC⟩,fun _=>rfl⟩
 have hfo:∀ (n:ℤ) (x:ℝ),fourier n (x:(AddCircle (2*pi)))=(Complex.exp (((n:ℝ)*x:ℝ)*Complex.I)):=by
  intro n x
  rw [fourier_coe_apply]
  congr 1
  rw [div_eq_iff hpi]
  push_cast
  ring
 have h1:∀ n:ℤ,‖fourierCoeff F n‖ <= w n.natAbs:=by
  intro n
  have e1:(∫ x in (0:ℝ)..(0+2*pi),fourier (-n) (x:(AddCircle (2*pi))) • F (x:(AddCircle (2*pi))))=JJ n f:=by
   unfold JJ
   rw [zero_add]
   refine intervalIntegral.integral_congr (fun x _=>?_)
   show fourier (-n) (x:(AddCircle (2*pi))) • F (x:(AddCircle (2*pi))) = Complex.exp (-(Complex.I*(n:ℂ))*(x:ℂ))*((((f x):ℝ):ℂ))
   rw [hfo,hF,smul_eq_mul]
   congr 2
   push_cast
   ring
  have h:=hJ n n.natAbs (by rw [Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs])
  have e3:fourierCoeff F n=(1/(2*pi):ℝ)•JJ n f :=
   (fourierCoeff_eq_intervalIntegral F n 0).trans (congrArg (fun z:ℂ=>(1/(2*pi):ℝ)•z) e1)
  rw [e3,norm_smul,norm_eq_abs,abs_of_pos (one_div_pos.2 two_pi_pos),one_div,inv_mul_le_iff₀ two_pi_pos]
  exact h
 have hwZ:Summable (fun n:ℤ=>w n.natAbs) :=
  Summable.of_nat_of_neg (f:=fun n:ℤ=>w n.natAbs) (by simpa using hw) (by simpa using hw)
 have h2:Summable (fourierCoeff F):=Summable.of_norm_bounded hwZ h1
 refine ⟨fourierCoeff F,h1,fun o=>?_⟩
 have h3:=has_pointwise_sum_fourier_series_of_summable h2 (o:(AddCircle (2*pi)))
 rw [hF] at h3
 refine h3.congr_fun (fun n=>?_)
 rw [hfo,smul_eq_mul]
private lemma fourier_cos {f:ℝ->ℝ} (hc:Continuous f) (hp:∀ x,f (x+2*pi)=f x) (he:∀ x,f (-x)=f x) (w:ℕ->ℝ) (hw:Summable w)
  (hJ:∀ (n:ℤ) (m:ℕ),‖(n:ℂ)‖=m->‖JJ n f‖<=2*pi*w m) :
  ∃ B:ℕ->ℝ,(∀ n,|B n|<=2*w n) ∧ ∀ o:ℝ,HasSum (fun n:ℕ=>B n*cos ((n:ℝ)*o)) (f o):=by
 obtain ⟨c,hc1,hc2⟩:=fc1 hc hp w hw hJ
 have hr:∀ n:ℤ,|(c n).re| <= w n.natAbs:=fun n=>(Complex.abs_re_le_norm _).trans (hc1 n)
 have hZ:∀ o:ℝ,HasSum (fun n:ℤ=>(c n).re*cos ((n:ℝ)*o)) (f o):=by
  intro o
  have a2:=hc2 (-o)
  rw [he] at a2
  have a3:=((hc2 o).add a2).mul_left (1/2:ℂ)
  have a4:=Complex.reCLM.hasSum a3
  have e0:Complex.reCLM ((1/2:ℂ)*(((((f o):ℝ):ℂ))+((((f o):ℝ):ℂ))))=f o:=by
   have e:(1/2:ℂ)*(((((f o):ℝ):ℂ))+((((f o):ℝ):ℂ)))=((((f o):ℝ):ℂ)):=by ring
   rw [e,Complex.reCLM_apply,Complex.ofReal_re]
  rw [<-e0]
  refine a4.congr_fun (fun n=>?_)
  have e1:=Complex.two_cos (((((n:ℝ)*o):ℝ):ℂ))
  have e2:(((((n:ℝ)*(-o)):ℝ):ℂ))=-(((((n:ℝ)*o):ℝ):ℂ)):=by push_cast; ring
  have e3:(1/2:ℂ)*(c n*(Complex.exp (((n:ℝ)*o:ℝ)*Complex.I))+c n*(Complex.exp (((n:ℝ)*((-o)):ℝ)*Complex.I))) = c n*((cos ((n:ℝ)*o):ℝ):ℂ):=by
   rw [e2,Complex.ofReal_cos]
   linear_combination (-(c n)/2)*e1
  have e4:=congrArg Complex.re e3
  rw [Complex.re_mul_ofReal] at e4
  exact e4.symm
 refine ⟨fun n=>(c (n:ℤ)).re+(c (-(n:ℤ))).re-(if n=0 then (c 0).re else 0),fun n=>?_,fun o=>?_⟩
 ·show |(c (n:ℤ)).re+(c (-(n:ℤ))).re-(if n=0 then (c 0).re else 0)| <= 2*w n
  have h1:=hr (n:ℤ)
  have h2:=hr (-(n:ℤ))
  rw [Int.natAbs_neg,Int.natAbs_natCast] at h2
  rw [Int.natAbs_natCast] at h1
  rcases Nat.eq_zero_or_pos n with h | h
  ·subst h
   have h3:(c ((0:ℕ):ℤ)).re+(c (-((0:ℕ):ℤ))).re-(if (0:ℕ)=0 then (c 0).re else 0) =
     (c ((0:ℕ):ℤ)).re:=by simp
   rw [h3]
   linarith [abs_nonneg (c ((0:ℕ):ℤ)).re]
  ·rw [if_neg h.ne',sub_zero]
   linarith [abs_add_le (c (n:ℤ)).re (c (-(n:ℤ))).re]
 ·have h1:=(hZ o).nat_add_neg
  have h2:=h1.sub (hasSum_ite_eq (0:ℕ) ((c 0).re))
  have e0:f o+(c 0).re*cos (((0:ℤ):ℝ)*o)-(c 0).re=f o:=by
   rw [Int.cast_zero,zero_mul,Real.cos_zero]
   ring
  rw [<-e0]
  refine h2.congr_fun (fun n=>?_)
  show ((c (n:ℤ)).re+(c (-(n:ℤ))).re-(if n=0 then (c 0).re else 0))*cos ((n:ℝ)*o) =
   (c (n:ℤ)).re*cos (((n:ℤ):ℝ)*o)+(c (-(n:ℤ))).re*cos (((-(n:ℤ):ℤ):ℝ)*o) - (if n=0 then (c 0).re else 0)
  rw [Int.cast_neg,Int.cast_natCast,neg_mul,Real.cos_neg]
  rcases Nat.eq_zero_or_pos n with h | h
  ·subst h
   simp
  ·rw [if_neg h.ne']
   ring
private def PB (n:ℕ) (M:ℝ) (f:ℝ->ℝ):Prop := ∃ q:ℕ->ℝ,(∀ x,f x=∑ i∈(range (n+1)),q i*x^i) ∧ ∑ i∈(range (n+1)),|q i|<=M
private lemma pb_lin {n:ℕ} {M M' L:ℝ} {f g h:ℝ->ℝ} (c d:ℝ) (hf:PB n M f) (hg:PB n M' g)
  (e:∀ x,h x=c*f x+d*g x) (hL:|c| *M+|d| *M'<=L):PB n L h:=by
 obtain ⟨q,h1,h2⟩:=hf
 obtain ⟨r,g1,g2⟩:=hg
 refine ⟨fun i=>c*q i+d*r i,fun x=>?_,le_trans ?_ hL⟩
 ·rw [e,h1,g1,mul_sum,mul_sum,<-sum_add_distrib]
  exact (sum_congr rfl) (fun i _=>by show _=(c*q i+d*r i)*x^i; ring)
 ·refine le_trans ?_ (add_le_add (mL h2 (abs_nonneg c)) (mL g2 (abs_nonneg d)))
  rw [mul_sum,mul_sum,<-sum_add_distrib]
  refine Finset.sum_le_sum (fun i _=>?_)
  rw [<-abs_mul,<-abs_mul]
  exact abs_add_le _ _
private lemma pb_x {n:ℕ} {M:ℝ} {f:ℝ->ℝ} (hf:PB n M f) : PB (n+1) M (fun x=>x*f x):=by
 obtain ⟨q,h1,h2⟩:=hf
 obtain ⟨g,g0,g1⟩:∃ g:ℕ->ℝ,g 0=0∧∀ i,g (i+1)=q i :=
  ⟨fun i=>if i=0 then 0 else q (i-1),by simp,fun i=>by simp⟩
 refine ⟨g,fun x=>?_,?_⟩
 ·show x*f x=∑ i∈(range ((n+1)+1)),g i*x^i
  rw [sum_range_succ',g0,zero_mul,add_zero,h1,mul_sum]
  exact (sum_congr rfl) (fun i _=>by rw [g1]; ring)
 ·rw [sum_range_succ',g0,abs_zero,add_zero]
  exact ((sum_congr rfl) (fun i _=>by rw [g1])).le.trans h2
private lemma pb_succ {n:ℕ} {M:ℝ} {f:ℝ->ℝ} (hf:PB n M f):PB (n+1) M f:=by
 obtain ⟨q,h1,h2⟩:=hf
 obtain ⟨g,g0,g1⟩:∃ g:ℕ->ℝ,(∀ i,i < n+1-> g i=q i)∧g (n+1)=0 :=
  ⟨fun i=>if i < n+1 then q i else 0,fun i hi=>if_pos hi,if_neg (lt_irrefl _)⟩
 refine ⟨g,fun x=>?_,?_⟩
 ·rw [sum_range_succ,g1,zero_mul,add_zero,h1]
  exact (sum_congr rfl) (fun i hi=>by rw [g0 i (mem_range.1 hi)])
 ·rw [sum_range_succ,g1,abs_zero,add_zero]
  exact ((sum_congr rfl) (fun i hi=>by rw [g0 i (mem_range.1 hi)])).le.trans h2
private def pp:ℕ->ℝ->ℝ
 | 0,_=>1
 | 1,x=>2*x-1
 | n+2,x=>2*(2*x-1)*pp (n+1) x-pp n x
private lemma pp_zero (x:ℝ):pp 0 x=1:=by first | rfl | simp only [pp]
private lemma pp_one (x:ℝ):pp 1 x=2*x-1:=by first | rfl | simp only [pp]
private lemma pp_succ (n:ℕ) (x:ℝ) : pp (n+2) x=2*(2*x-1)*pp (n+1) x-pp n x:=by first | rfl | simp only [pp]
private lemma pp_cos (o:ℝ) (n:ℕ) : pp n (xx o)=cos ((n:ℝ)*o)∧pp (n+1) (xx o)=cos (((n:ℝ)+1)*o):=by
 have hx:2*xx o-1=cos o:=by unfold xx; ring
 induction n with
 | zero =>
  constructor
  ·rw [pp_zero,Nat.cast_zero,zero_mul,Real.cos_zero]
  ·rw [zero_add,pp_one,hx,Nat.cast_zero,zero_add,one_mul]
 | succ n ih =>
  obtain ⟨h1,h2⟩:=ih
  refine ⟨by rw [h2,Nat.cast_add,Nat.cast_one],?_⟩
  have e3:(((n+1:ℕ):ℝ)+1)*o=((n:ℝ)+1)*o+o:=by push_cast; ring
  have e4:(n:ℝ)*o=((n:ℝ)+1)*o-o:=by ring
  rw [show pp (n+1+1) (xx o)=_ from pp_succ n _,h1,h2,hx,e3,e4,Real.cos_add,Real.cos_sub]
  ring
private lemma pb_pp (n:ℕ):PB n (7^n) (pp n)∧PB (n+1) (7^(n+1)) (pp (n+1)):=by
 induction n with
 | zero =>
  have h0:PB 0 (7^0) (pp 0):=⟨fun _=>1,fun x=>by rw [pp_zero]; simp,by simp⟩
  refine ⟨h0,pb_lin 2 (-1) (pb_x h0) (pb_succ h0) (fun x=>?_) ?_⟩
  ·show pp (0+1) x=2*(x*pp 0 x)+(-1)*pp 0 x
   rw [zero_add,pp_one,pp_zero]
   ring
  ·rw [abs_neg,abs_one,abs_two]
   norm_num
 | succ n ih =>
  obtain ⟨h1,h2⟩:=ih
  refine ⟨h2,pb_lin 4 (-1) (pb_x h2) (pb_lin (h:=fun x=>2*pp (n+1) x+1*pp n x) 2 1 (pb_succ h2)
   (pb_succ (pb_succ h1)) (fun _=>rfl) (le_refl _)) (fun x=>?_) ?_⟩
  ·show pp (n+1+1) x=4*(x*pp (n+1) x)+(-1)*(2*pp (n+1) x+1*pp n x)
   rw [show pp (n+1+1) x=_ from pp_succ n x]
   ring
  ·have h7:(0:ℝ) < 7^n:=by positivity
   rw [abs_neg,abs_one,abs_of_pos (by norm_num:(0:ℝ) < 4),abs_two]
   have e1:(7:ℝ)^(n+1)=7*7^n:=by ring
   have e2:(7:ℝ)^(n+1+1)=49*7^n:=by ring
   rw [e1,e2]
   linarith
private lemma pb_sum (B:ℕ->ℝ) (N:ℕ) : PB N (∑ n∈(range (N+1)),|B n| *7^n) (fun x=>∑ n∈(range (N+1)),B n*pp n x):=by
 induction N with
 | zero => exact pb_lin (B 0) 0 (pb_pp 0).1 (pb_pp 0).1 (fun x=>by simp) (by simp)
 | succ N ih =>
  refine pb_lin 1 (B (N+1)) (pb_succ ih) (pb_pp (N+1)).1 (fun x=>?_) (le_of_eq ?_)
  ·show ∑ n∈range (N+1+1),B n*pp n x=1*(∑ n∈(range (N+1)),B n*pp n x)+B (N+1)*pp (N+1) x
   rw [one_mul,sum_range_succ _ (N+1)]
  ·rw [abs_one,one_mul,sum_range_succ _ (N+1)]
private lemma summable_exp_sqrt' {J:ℝ} (hJ:0 < J) : Summable (fun n:ℕ=>(exp (-(J*sqrt n)))) ∧
   ∑' n:ℕ,(exp (-(J*sqrt n))) <= 1+24/J^4*∑' n:ℕ,(1/((n+1:ℕ):ℝ)^2):=by
 have hb:∀ n:ℕ,(exp (-(J*sqrt ((n+1:ℕ))))) <= (Nat.factorial 4:ℕ)/J^4*(1/((n+1:ℕ):ℝ)^2):=by
  intro n
  have hm:(0:ℝ) < ((n+1:ℕ):ℝ):=Nat.cast_pos.2 (Nat.succ_pos n)
  generalize ((n+1:ℕ):ℝ)=m at hm ⊢
  have hs:sqrt m*sqrt m=m:=Real.mul_self_sqrt hm.le
  have ht:0<=J*sqrt m:=by positivity
  have h2:=Real.pow_div_factorial_le_exp (J*sqrt m) ht 4
  have h4:(J*sqrt m)^4=J^4*m^2:=by
   calc (J*sqrt m)^4=J^4*(sqrt m*sqrt m)^2:=by ring
    _=J^4*m^2:=by rw [hs]
  rw [h4] at h2
  have h5:0 < J^4*m^2/(Nat.factorial 4:ℕ):=by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h5 h2).trans (le_of_eq ?_)
  rw [inv_div,div_mul_div_comm,mul_one]
 have hs:Summable (fun n:ℕ=>((Nat.factorial 4:ℕ):ℝ)/J^4*(1/((n+1:ℕ):ℝ)^2)) :=
  ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
 have h:=Summable.of_nonneg_of_le (fun n:ℕ=>(Real.exp_nonneg _)) hb hs
 have hS:=(summable_nat_add_iff (f:=fun n:ℕ=>(exp (-(J*sqrt n)))) 1).1 h
 refine ⟨hS,?_⟩
 have h1:=hS.sum_add_tsum_nat_add 1
 rw [Finset.sum_range_one] at h1
 rw [<-h1]
 have h2:=h.tsum_le_tsum hb hs
 rw [tsum_mul_left] at h2
 have h3:((Nat.factorial 4:ℕ):ℝ)=24:=by norm_num [Nat.factorial]
 rw [h3] at h2
 have h4:exp (-(J*sqrt ((0:ℕ):ℝ)))=1:=by simp
 rw [h4]
 linarith
private lemma summable_exp_sqrt {J:ℝ} (hJ:0 < J) : Summable (fun n:ℕ=>(exp (-(J*sqrt n)))):=(summable_exp_sqrt' hJ).1
private lemma tail_bound {J D s:ℝ} (hJ:0 < J) (hD:0<=D) {B t:ℕ->ℝ}
  (hB:∀ n:ℕ,|B n|<=D*(exp (-(J*sqrt n)))) (ht:∀ n,|t n|<=1)
  (hs:HasSum (fun n=>B n*t n) s) (N:ℕ) :
  |∑ n∈(range (N+1)),B n*t n-s| <= D*(∑' n:ℕ,(exp (-((J/2)*sqrt n))))*(exp (-((J/2)*sqrt N))):=by
 have hJ2:0 < J/2:=by linarith
 have hZ:=summable_exp_sqrt hJ2
 have h1:=hs.summable.sum_add_tsum_nat_add (N+1)
 rw [hs.tsum_eq] at h1
 have h2:=hZ.sum_add_tsum_nat_add (N+1)
 have h3:0<=∑ n∈(range (N+1)),(exp (-((J/2)*sqrt n))) := Finset.sum_nonneg (fun n _=>(Real.exp_nonneg _))
 have hZ':Summable (fun i:ℕ=>(exp (-((J/2)*sqrt ((i+(N+1):ℕ)))))) :=(summable_nat_add_iff (f:=fun n:ℕ=>(exp (-((J/2)*sqrt n)))) (N+1)).2 hZ
 have hp:∀ i:ℕ,‖B (i+(N+1))*t (i+(N+1))‖ <= D*(exp (-((J/2)*sqrt N))) * (exp (-((J/2)*sqrt ((i+(N+1):ℕ))))):=by
  intro i
  have e1:|B (i+(N+1))| *|t (i+(N+1))|<=|B (i+(N+1))| *1 := mL (ht _) (abs_nonneg _)
  have e2:sqrt N<= sqrt (i+(N+1):ℕ) := Real.sqrt_le_sqrt (Nat.cast_le.2 (by omega))
  have e3:(exp (-(J*sqrt ((i+(N+1):ℕ))))) <= (exp (-((J/2)*sqrt N))) * (exp (-((J/2)*sqrt ((i+(N+1):ℕ))))):=by
   rw [<-exp_add]
   refine exp_le_exp.2 ?_
   have e4:=mL e2 hJ2.le
   linarith
  have e5:=mL e3 hD
  have e6:=hB (i+(N+1))
  rw [norm_eq_abs,abs_mul]
  linarith
 have h4:=tsum_of_norm_bounded (hZ'.hasSum.mul_left (D*(exp (-((J/2)*sqrt N))))) hp
 rw [norm_eq_abs] at h4
 have h5:∑ n∈(range (N+1)),B n*t n-s = -∑' i:ℕ,B (i+(N+1))*t (i+(N+1)):=by linarith
 rw [h5,abs_neg]
 refine h4.trans ?_
 have h6:(∑' i:ℕ,(exp (-((J/2)*sqrt ((i+(N+1):ℕ)))))) <= ∑' n:ℕ,(exp (-((J/2)*sqrt n))):=by linarith
 have h7:=mL h6 (mul_nonneg hD (exp_pos (-(J/2*sqrt N))).le)
 linarith
private lemma expansion (hP:Good A a b P) (hA:1<=A) (ha:0 < a) (hb:0 < b) (l:ℕ):∃ B:ℕ->ℝ,
  (∀ n:ℕ,|B n|<=2*A*exp 1*exp (b+1)^l * (exp (-(((1/(3*sqrt (A*exp b))))*sqrt n)))) ∧
  ∀ o:ℝ,HasSum (fun n:ℕ=>B n*cos ((n:ℝ)*o)) (uu P l 0 0 o):=by
 have hA0:0 < A:=by linarith
 have hJ:0 < (1/(3*sqrt (A*exp b))):=by positivity
 have hwe:∀ m:ℕ,A*(exp ((l:ℝ)*b)) * exp ((l:ℝ)+1-sqrt m/(3*sqrt (A*exp b))) = A*exp 1*exp (b+1)^l * (exp (-(((1/(3*sqrt (A*exp b))))*sqrt m))):=by
  intro m
  have h:(exp ((l:ℝ)*b)) * exp ((l:ℝ)+1-sqrt m/(3*sqrt (A*exp b))) = exp 1*(exp ((l:ℝ)*((b+1)))) * (exp (-(((1/(3*sqrt (A*exp b))))*sqrt m))):=by
   rw [<-exp_add,<-exp_add,<-exp_add]
   congr 1
   ring
  rw [exp_nat_mul (b+1) l] at h
  linear_combination A*h
 have hev:∀ x,uu P l 0 0 (-x)=uu P l 0 0 x:=by
  intro x
  unfold uu hh xx
  rw [Real.cos_neg,pow_zero,pow_zero]
 obtain ⟨B,h1,h2⟩:=fourier_cos (uu_cont hP ha l 0 0) (uu_per P l 0 0) hev (fun m:ℕ=>A*exp 1*exp (b+1)^l *
   (exp (-(((1/(3*sqrt (A*exp b))))*sqrt m)))) ((summable_exp_sqrt hJ).mul_left _)
  (fun n m h=>(coeff_bound hP hA ha hb l n m h).trans_eq (by rw [hwe]))
 exact ⟨B,fun n=>by simpa only [mul_assoc] using h1 n,h2⟩
private lemma sum_shift (l N:ℕ) (f:ℕ->ℝ) : ∑ k∈Icc l (l+N),f k=∑ i∈(range (N+1)),f (l+i):=by
 have h:Icc l (l+N)=Finset.Ico l (l+N+1):=by
  ext k
  rw [Finset.mem_Icc,Finset.mem_Ico]
  omega
 have h2:l+N+1-l=N+1:=(by omega)
 rw [h,Finset.sum_Ico_eq_sum_range,h2]

private lemma uu_at {P:ℕ->ℝ->ℝ} (l:ℕ) {E:ℝ} (hE:0<=E) : ∃ o:ℝ,xx o=exp (-E)∧uu P l 0 0 o=P 0 E*(exp ((l:ℝ)*E)):=by
 have h0:=exp_pos (-E)
 have h1:exp (-E)<=1:=Real.exp_le_one_iff.2 (by linarith)
 have hx:xx (Real.arccos (2*exp (-E)-1))=exp (-E):=by
  unfold xx
  rw [Real.cos_arccos (by linarith) (by linarith)]
  ring
 refine ⟨Real.arccos (2*exp (-E)-1),hx,?_⟩
 unfold uu hh
 rw [hx,Real.log_exp,neg_neg,pow_zero,mul_one]
end

/-- **Polynomial filter with the dependence on the Gevrey constant.** -/
theorem filter_dep (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ A : ℝ, 1 ≤ A → ∀ F ∈ Gevrey A a b, ∀ N : ℕ,
      ∃ q : ℕ → ℝ,
        (∀ E : ℝ, 0 ≤ E →
          |∑ k ∈ Finset.Icc 1 (1 + N), q k * Real.exp (-(k * E)) - F E| ≤ C * A ^ 3 * Real.exp (-(c * Real.sqrt (N / A)))) ∧
        ∑ k ∈ Finset.Icc 1 (1 + N), |q k| ≤ C * A ^ 3 * C ^ N := by
 have hb:0 < b:=ha.trans hab
 obtain ⟨W,hWd⟩:∃ W:ℝ,W=∑' n:ℕ,(1/((n+1:ℕ):ℝ)^2):=⟨_,rfl⟩
 have hW0:0<=W:=by rw [hWd]; exact tsum_nonneg (fun n=>by positivity)
 obtain ⟨Y,hYd⟩:∃ Y:ℝ,Y=exp (b+1):=⟨_,rfl⟩
 have hY:0 < Y:=by rw [hYd]; exact exp_pos _
 obtain ⟨C₁,hC₁⟩:∃ C₁:ℝ,C₁=1+24*1296*exp b^2*W:=⟨_,rfl⟩
 have hC₁0:1<=C₁:=by rw [hC₁]; exact le_add_of_nonneg_right (by positivity)
 obtain ⟨C,hCd⟩:∃ C:ℝ,C=2*exp 1*Y*C₁+7:=⟨_,rfl⟩
 have hC7:7<=C:=by rw [hCd]; exact le_add_of_nonneg_left (by positivity)
 refine ⟨C,1/(6*sqrt (exp b)),by linarith,by positivity,?_⟩
 intro A hA F hF N
 have hA0:0 < A:=by linarith
 obtain ⟨J,hJd⟩:∃ J:ℝ,J=(1/(3*sqrt (A*exp b))):=⟨_,rfl⟩
 have hJ:0 < J:=by rw [hJd]; positivity
 have hJ2:0 < J/2:=by linarith
 have hsZ:=summable_exp_sqrt hJ2
 obtain ⟨Z,hZd⟩:∃ Z:ℝ,Z=∑' n:ℕ,(exp (-((J/2)*sqrt n))):=⟨_,rfl⟩
 have hZ0:0<=Z:=by rw [hZd]; exact tsum_nonneg (fun n=>(Real.exp_nonneg _))
 obtain ⟨X,hXd⟩:∃ X:ℝ,X=2*A*exp 1:=⟨_,rfl⟩
 have hX0:0 < X:=by rw [hXd]; positivity
 have hC0:0 < C:=by linarith
 have hs0:0 < sqrt (A*exp b):=Real.sqrt_pos.2 (by positivity)
 have hs4:sqrt (A*exp b)^4=A^2*exp b^2:=by
  have h:=Real.sq_sqrt (by positivity:0<=A*exp b)
  calc sqrt (A*exp b)^4=(sqrt (A*exp b)^2)^2:=by ring
   _=A^2*exp b^2:=by rw [h]; ring
 have hZA:Z<=C₁*A^2:=by
  have h:=(summable_exp_sqrt' hJ2).2
  rw [<-hZd,<-hWd] at h
  have h1:24/(J/2)^4=24*1296*exp b^2*A^2:=by
   have h2:(J/2)^4*(1296*(A^2*exp b^2))=1:=by
    rw [<-hs4,hJd]
    field_simp
    norm_num
   have h3:(J/2)^4≠0:=pow_ne_zero 4 hJ2.ne'
   rw [div_eq_iff h3]
   linear_combination (-24)*h2
  rw [h1] at h
  have h4:1<=A^2:=one_le_pow₀ hA
  rw [hC₁]
  nlinarith
 obtain ⟨l,hl⟩:∃ l:ℕ,l=1:=⟨1,rfl⟩
 rw [<-hl]
 have hCl:X*Y^l*Z<=C*A^3:=by
  rw [hl,pow_one,hXd]
  have h1:2*A*exp 1*Y*Z<=2*A*exp 1*Y*(C₁*A^2):=mL hZA (by positivity)
  have h2:0<=7*A^3:=by positivity
  rw [hCd]
  nlinarith
 have hJN:J/2*sqrt N=1/(6*sqrt (exp b))*sqrt (N/A):=by
  rw [hJd,Real.sqrt_div (Nat.cast_nonneg N),Real.sqrt_mul hA0.le]
  have h1:0 < sqrt A:=Real.sqrt_pos.2 hA0
  have h2:0 < sqrt (exp b):=Real.sqrt_pos.2 (exp_pos b)
  field_simp
  ring
 have hD:0<=X*Y^l:=by positivity
 obtain ⟨B,hB,hsum⟩:=expansion (good_of_gevrey hF) hA ha hb l
 rw [<-hJd,<-hXd,<-hYd] at hB
 obtain ⟨q,hq1,hq2⟩:=pb_sum B N
 refine ⟨fun k=>q (k-l),fun E hE=>?_,?_⟩
 ·obtain ⟨o,ho1,ho2⟩:=uu_at (P:=fun j=>iteratedDeriv j F) l hE
  have hs:=hsum o
  rw [ho2] at hs
  have ht:=tail_bound hJ hD hB (fun n=>Real.abs_cos_le_one ((n:ℝ)*o)) hs N
  rw [<-hZd] at ht
  have hP:∑ n∈(range (N+1)),B n*cos ((n:ℝ)*o) = ∑ i∈(range (N+1)),q i*exp (-E)^i:=by
   have h:∑ n∈(range (N+1)),B n*pp n (exp (-E)) = ∑ i∈(range (N+1)),q i*exp (-E)^i:=hq1 (exp (-E))
   rw [<-h]
   refine (sum_congr rfl) (fun n _=>?_)
   rw [<-ho1,(pp_cos o n).1]
  rw [hP] at ht
  have hS:∑ k∈Icc l (l+N),q (k-l)*exp (-((k:ℝ)*E)) = exp (-((l:ℝ)*E))*∑ i∈(range (N+1)),q i*exp (-E)^i:=by
   rw [sum_shift l N (fun k=>q (k-l)*exp (-((k:ℝ)*E))),mul_sum]
   refine (sum_congr rfl) (fun i _=>?_)
   show q (l+i-l)*exp (-(((l+i:ℕ):ℝ)*E)) = exp (-((l:ℝ)*E))*(q i*exp (-E)^i)
   have e1:l+i-l=i:=(by omega)
   have e2:exp (-(((l+i:ℕ):ℝ)*E)) = exp (-((l:ℝ)*E))*exp (-E)^i:=by
    rw [<-exp_nat_mul,<-exp_add]
    congr 1
    push_cast
    ring
   rw [e1,e2]
   ring
  have hF0:F E=exp (-((l:ℝ)*E)) * (iteratedDeriv 0 F E*(exp ((l:ℝ)*E))):=by
   have e:exp (-((l:ℝ)*E))*(exp ((l:ℝ)*E))=1:=by
    rw [<-exp_add,neg_add_cancel,exp_zero]
   rw [iteratedDeriv_zero]
   linear_combination (-F E)*e
  show |∑ k∈Icc l (l+N),q (k-l)*exp (-((k:ℝ)*E))-F E| <= C*A^3*(exp (-(1/(6*sqrt (exp b))*sqrt (N/A))))
  rw [hS,hF0,<-mul_sub,abs_mul,abs_of_pos (exp_pos _),<-hJN]
  have h8:0<=(l:ℝ)*E:=by positivity
  have h9:exp (-((l:ℝ)*E))<=1:=Real.exp_le_one_iff.2 (by linarith)
  have h10:=ht.trans (mR hCl (Real.exp_nonneg _))
  calc _ <= 1*(C*A^3*(exp (-((J/2)*sqrt N)))):=mul_le_mul h9 h10 (abs_nonneg _) zero_le_one
   _=_:=one_mul _
 ·show ∑ k∈Icc l (l+N),|q (k-l)|<=C*A^3*C^N
  rw [sum_shift l N (fun k=>|q (k-l)|)]
  have h1:∑ i∈(range (N+1)),|q (l+i-l)|=∑ i∈(range (N+1)),|q i| :=(sum_congr rfl) (fun i _=>by rw [Nat.add_sub_cancel_left])
  refine h1.le.trans (hq2.trans ?_)
  have h2:∀ n∈(range (N+1)),|B n| *7^n <= X*Y^l*7^N*(exp (-((J/2)*sqrt n))):=by
   intro n hn
   have hnN:n<=N:=Nat.lt_succ_iff.1 (mem_range.1 hn)
   have e1:(7:ℝ)^n<=7^N:=pow_le_pow_right₀ (by norm_num) hnN
   have e2:(exp (-(J*sqrt n)))<= (exp (-((J/2)*sqrt n))):=by
    refine exp_le_exp.2 ?_
    have e3:0<=J/2*sqrt n:=by positivity
    linarith
   have e4:=(hB n).trans (mL e2 hD)
   refine (mul_le_mul e4 e1 (by positivity) (by positivity)).trans (le_of_eq ?_)
   ring
  have h3:∑ n∈(range (N+1)),(exp (-((J/2)*sqrt n)))<=Z:=by
   rw [hZd]
   exact hsZ.sum_le_tsum _ (fun n _=>(Real.exp_nonneg _))
  calc ∑ n∈(range (N+1)),|B n| *7^n
    <= ∑ n∈(range (N+1)),X*Y^l*7^N*(exp (-((J/2)*sqrt n))) := Finset.sum_le_sum h2
   _=X*Y^l*7^N*∑ n∈(range (N+1)),(exp (-((J/2)*sqrt n))) :=(mul_sum _ _ _).symm
   _<=X*Y^l*7^N*Z:=mL h3 (by positivity)
   _=X*Y^l*Z*7^N:=by ring
   _<=C*A^3*C^N:=mul_le_mul hCl (pow_le_pow_left₀ (by norm_num) hC7 N) (by positivity) (by positivity)

end Clus

end IsingCompleteness
