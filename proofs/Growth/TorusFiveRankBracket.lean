import TorusFiveRankHeights
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

open Extension

theorem ceiling (pp:q.Prime) (x:ℕ) (hx:1<x) :
    q*x≤q^(2+(Nat.clog q x-1)) ∧ q^(2+(Nat.clog q x-1))≤q*(q*x):=by
  have pos:0<Nat.clog q x:=by
    by_contra! h
    have :=(Nat.clog_le_iff_le_pow pp.one_lt).mp h
    simp at this
    omega
  rw [show 2+(Nat.clog q x-1)=Nat.clog q x+1 by omega,pow_succ']
  refine ⟨Nat.mul_le_mul_left q (Nat.le_pow_clog pp.one_lt _),Nat.mul_le_mul_left _ ?_⟩
  have g:=Nat.pow_pred_clog_lt_self q hx
  have z:=Nat.mul_le_mul_left q g.le
  rwa [←pow_succ',show (Nat.clog q x).pred+1=Nat.clog q x from Nat.succ_pred_eq_of_pos pos] at z

theorem bracket (h:apart s S) (eq:m=∏q∈S,q) (hp:p.Prime) (large:12*m+4≤p) :
    p^2*(m*(p+1)^S.card) ≤ exactFormula (m*p) ∧
    exactFormula (m*p) ≤ p^2*(m*(m*(p+1))^S.card):=by
  have hm:0<m:=h.pos.trans_le eq.ge
  have hi:1<m*p:=hp.one_lt.trans_le (Nat.le_mul_of_pos_left _ hm)
  have cond:∀q∈m.primeFactors, Linear.Range q p:=by
    intro q hq
    have := Nat.le_of_dvd hm (Nat.mem_primeFactors.mp hq).2.1
    exact Or.inr (by omega)
  obtain ⟨l,r⟩:=sandwich hm hp (by omega) cond
  have pos:0<exactFormula (m*p):=(formula_period _ hi).1.1.1
  have rh:0<Extension.hi m p:=Nat.mul_pos (Nat.pow_pos hp.pos)
    (prod_pos (fun _ z=>Nat.pow_pos (Nat.mem_primeFactors.mp z).1.pos))
  have pf:m.primeFactors=S:=by rw [eq,h.primes]
  have term (q:ℕ) (hq:q∈S) : component m q=2 ∧ q*ordCompl[q] m=m:=by
    have fact:m.factorization q=1:=by rw [eq,h.single hq]
    obtain ⟨pr,gt⟩:=h.1 _ hq
    constructor
    · rw [component,fact,pow_one,formula_odd_prime q pr (by omega),Nat.factorization_pow_self pr]
    have w:=Nat.ordProj_mul_ordCompl_eq_self m q
    rw [fact,pow_one] at w
    rwa [fact,pow_one]
  constructor
  · apply le_trans _ (Nat.le_of_dvd pos l)
    rw [lo,pf]
    apply Nat.mul_le_mul_left
    conv => lhs; lhs; rw [eq]
    rw [←prod_const,←prod_mul_distrib]
    apply prod_le_prod
    intro q hq
    rw [(term _ hq).1]
    exact (ceiling (h.1 q hq).1 _ (by have:=hp.pos;omega)).1
  apply (Nat.le_of_dvd rh r).trans
  rw [Extension.hi,pf]
  apply Nat.mul_le_mul_left
  conv => rhs; lhs; rw [eq]
  rw [←prod_const,←prod_mul_distrib]
  apply prod_le_prod
  intro q hq
  have v:1<ordCompl[q] m*(p+1):=by
    have a:=Nat.ordCompl_pos q hm.ne'
    have b:=hp.pos
    exact lt_of_lt_of_le (by omega:1<p+1) (Nat.le_mul_of_pos_left _ a)
  have w:=(ceiling (h.1 _ hq).1 _ v).2
  rw [(term _ hq).1]
  rwa [←mul_assoc q (ordCompl[q] m) (p+1),(term _ hq).2] at w

#print axioms bracket

end Torus.Distribution.Rank
