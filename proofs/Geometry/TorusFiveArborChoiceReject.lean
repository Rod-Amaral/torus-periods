import TorusFiveArborChoiceLaw
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

open Orders
theorem DeepAt.globalFast (odd:2<p) (H:Feasible p (a+1) (a+D+2) z)
    (E:DeepAt p a (a+1) D z x) (hx:x<p^a) (hy:y<p^(a+1)):Fast p a D z x y:=by
  intro j J A Q
  have B:∃s:ZMod p,matchAt p D j s ((y:ℤ)-x) (z y-z x):=by
    by_cases C:(p:ℤ)^(j+D+1)∣z y-z x
    · exact ⟨0,by simpa [matchAt,Int.modEq_zero_iff_dvd,show j+1+D=j+D+1 by omega] using C⟩
    obtain ⟨s,_,K⟩:=slopeExists A (show Exact p (j+D) (z y-z x) from ⟨Q,C⟩)
    exact ⟨s,K⟩
  obtain ⟨s,K⟩:=B
  have L:wt a D s ((y:ℤ)-x) (z y-z x)≤exterior (a+1) D a s z x:=
    single_le_sum (f:=fun y:ℕ=>wt a D s ((y:ℤ)-x) (z y-z x))
      (fun _ _=>Nat.zero_le _) (mem_range.mpr hy)
  rw [wt_exact s D J A,ite_eq_left K,E.blocked odd H hx s] at L
  exact (Nat.pow_pos (prime p).pos).not_ge L

omit [Fact p.Prime] in
theorem replaceFirst (X:x≡i [MOD p^a]) (J:j<a) (A:Exact p j ((y:ℤ)-x)):
    Exact p j ((i:ℤ)-y):=by
  have B:(x:ℤ)≡i [ZMOD (p:ℤ)^a]:=by rwa [←Int.natCast_pow,Int.natCast_modEq_iff]
  have C:=B.sub_right (y:ℤ)
  constructor
  · apply (C.of_dvd (pow_dvd_pow _ J.le)).dvd_iff.mp
    rw [←neg_sub]
    exact dvd_neg.mpr A.1
  intro T
  have Q:=(C.of_dvd (pow_dvd_pow _ J)).dvd_iff.mpr T
  rw [←neg_sub] at Q
  exact A.2 (dvd_neg.mp Q)

/-- A rejection is detected by the first digit where the more stable
group varies. Its representative remains fixed at the precision tested. -/
def Reject (p a D:ℕ) (z:ℕ→ℤ) (x u:ℕ):Prop:=
  ∃y<p^a, x≠y ∧ Shallower p a (a+1) z x y ∧
    ∃c<D,DeepAt p a (a+1) c z y ∧ ¬DeepAt p a (a+1) (c+1) z y ∧
      ∃j<a,Exact p j ((y:ℤ)-x) ∧ (p:ℤ)^(j+c+1) ∣ z u-z y

theorem reject_iff (odd:2<p) (H:Feasible p (a+1) (a+D+2) z)
    (hi:i<p^(a+1)) (X:x≡i [MOD p^a]):
    ¬Allowed p a (a+1) D z x i ↔ Reject p a D z x i:=by
  constructor
  · intro N
    unfold Allowed at N
    push Not at N
    obtain ⟨y,hy,xy,R,B⟩:=N
    obtain ⟨c,K,E,Q,C⟩:=internal_last odd H hy
    obtain ⟨j,J,A,L⟩:=B c (by omega) E
    have V:=replaceFirst X J A
    have W:(p:ℤ)^(j+c) ∣ z i-z y:=by rw [←neg_sub];exact dvd_neg.mpr L
    have S:c<D:=by
      by_contra! h
      have U:c=D:=by omega
      subst c
      exact E.globalFast odd H hy hi j J V W
    exact ⟨y,hy,xy,R,c,S,E,Q,j,J,A,not_not.mp (fun T=>C i hi j J V ⟨W,T⟩)⟩
  rintro ⟨y,hy,xy,R,c,_,_,Q,j,J,A,L⟩ M
  obtain ⟨d,_,E,S⟩:=M y hy xy R
  have K:d≤c:=le_of_not_gt (fun U=>Q (E.lower U))
  apply S _ J A
  rw [←neg_sub]
  exact dvd_neg.mpr ((pow_dvd_pow _ (by omega:j+d≤j+c+1)).trans L)

#print axioms reject_iff

end Divide

end Chain

end Torus
