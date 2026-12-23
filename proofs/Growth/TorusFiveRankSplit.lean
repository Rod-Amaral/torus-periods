import TorusFiveRankPrime
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

theorem separate (hy:43+s<Y) (hs:0<s) (pos:0<m) (le:m≤N)
    (card:m.primeFactors.card=k+2) (sq:NoSquare (Y^s) m)
    (lo:((Y^s)^3)^(k+2)<m) (no:¬ clear s (k+2) m) :
    m∈placed (Y^s) N (defects s Y N k):=by
  let f (q:ℕ):=m.factorization q
  have data (q:ℕ) (hq:q∈m.primeFactors) : q.Prime ∧ 0<f q ∧ q^f q≤N:=by
    obtain ⟨pq,dv,h⟩:=Nat.mem_primeFactors.mp hq
    exact ⟨pq,pq.factorization_pos_of_dvd h dv,(Nat.le_of_dvd pos (Nat.ordProj_dvd m q)).trans le⟩
  have ex:∃p∈m.primeFactors,Y^s<p:=by
    by_contra! no
    apply lo.not_ge
    calc
      _ = ∏q∈m.primeFactors,q^f q:=(Nat.prod_primeFactors_pow_factorization pos.ne')
      _ ≤ ∏_q∈m.primeFactors,(Y^s)^3:=by
        apply prod_le_prod
        intro q hq
        have pp:=(data q hq).1
        have low:q^(f q/2)≤Y^s:=by
          apply le_of_not_gt
          intro w
          apply sq _ w
          rw [←pow_mul]
          exact (pow_dvd_pow q (show f q/2*2≤f q by omega)).trans (Nat.ordProj_dvd m q)
        calc
          _ ≤ q^(f q/2*2+1):=Nat.pow_le_pow_right pp.pos (by omega)
          _ = (q^(f q/2))^2*q:=by rw [pow_succ,pow_mul]
          _ ≤ _:=by rw [show (Y^s)^3=(Y^s)^2*Y^s by ring];exact Nat.mul_le_mul (Nat.pow_le_pow_left low _) (no _ hq)
      _ = _:=by rw [prod_const,card]
  obtain ⟨p,hp,big⟩:=ex
  obtain ⟨pp,pf,_⟩:=data _ hp
  have ep:f p=1:=by
    by_contra ne
    exact sq p big ((pow_dvd_pow p (show 2≤f p by omega)).trans (Nat.ordProj_dvd m p))
  let T:=m.primeFactors.erase p
  let r:=∏q∈T,q^f q
  have eq:m=r*p:=by
    conv => lhs;rw [Nat.prod_primeFactors_pow_factorization pos.ne',←mul_prod_erase _ _ hp]
    change p^f p*r=_
    rw [ep,pow_one,mul_comm]
  have z:r∈defects s Y N k:=by
    by_contra ban
    have sz:T.card=k+1:=by rw [show T=m.primeFactors.erase p from rfl,card_erase_of_mem hp,card];omega
    obtain ⟨simpl,pr,dist⟩:=unmarked (f:=f) sz (fun _ z=>data _ (mem_of_mem_erase z)) ban
    have huge:Y<p:=(Nat.le_pow hs).trans_lt big
    have find (q:ℕ) (hq:q∈m.primeFactors) (ne:q≠p) : q∈T:=mem_erase.mpr ⟨ne,hq⟩
    apply no
    refine ⟨m.primeFactors,card,⟨?_,?_⟩,?_⟩
    · intro q hq
      by_cases ne:q=p
      · subst q;exact ⟨pp,hy.trans huge⟩
      exact pr _ (find _ hq ne)
    · intro a ha b hb lt
      by_cases h:b=p
      · subst b
        exact (Nat.pow_le_pow_left (simpl _ (find _ ha lt.ne)).2 _).trans_lt big
      have bt:=find _ hb h
      have at':a≠p:=(lt.trans_le (simpl _ bt).2).trans huge |>.ne
      exact dist _ (find _ ha at') _ bt lt
    apply (Nat.prod_primeFactors_pow_factorization pos.ne').trans
    apply prod_congr rfl
    intro q hq
    change q^f q=q
    by_cases ne:q=p
    · subst q;rw [ep,pow_one]
    rw [(simpl _ (find _ hq ne)).1,pow_one]
  rw [eq]
  have pr:0<r:=Nat.pos_of_mul_pos_right (eq ▸ pos : 0<r*p)
  have cut:p≤N/r:=(Nat.le_div_iff_mul_le pr).mpr ((mul_comm p r).le.trans (eq.ge.trans le))
  exact mem_across (f:=fun a=>band (Y^s) (N/a)) z (mem_filter.mpr ⟨up_iff.mpr ⟨pp,cut⟩,big⟩)

#print axioms separate

end Torus.Distribution.Rank
