import TorusFiveArborChainInside
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

omit [Fact p.Prime] in
theorem sum_copies {q:ℕ} (g:ℕ→ℕ) (k:ℕ):
    (∑y∈range (q*k),g (y%q))=k*∑y∈range q,g y:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.succ_mul]
    congr 1
    apply sum_congr rfl
    intro x h
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp h)]

theorem no_deep {X Z:ℤ} (N:s≠0) (E:Exact p j X)
    (Q:(p:ℤ)^(j+1+d)∣Z):¬matchAt p d j s X Z:=by
  intro T
  have P:=T.dvd_iff.mp Q
  rw [show j+1+d=d+(j+1) by omega,pow_add _ d,mul_assoc] at P
  have K:=Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)) P
  apply E.2
  apply (Nat.prime_iff_prime_int.mp (prime p)).pow_dvd_of_dvd_mul_left _ _ K
  intro L
  rw [←Int.modEq_zero_iff_dvd,←ZMod.intCast_eq_intCast_iff,
    Int.cast_natCast,Int.cast_zero,ZMod.natCast_zmod_val] at L
  exact N L

theorem joined_weight (N:s≠0) (L:Lip p w) (bd:d<b) (x y:ℕ):
    wt (a+k) d s ((y:ℤ)-x) (join p a b z w y-join p a b z w x)=
      wt a d s ((↑(y%p^a):ℤ)-↑(x%p^a)) (z (y%p^a)-z (x%p^a)):=by
  have J {i:ℕ} (le:i≤a): (p:ℤ)^i∣(y:ℤ)-x ↔ (p:ℤ)^i∣(↑(y%p^a):ℤ)-↑(x%p^a):=
    (((firstInput p a y).sub (firstInput p a x)).of_dvd (pow_dvd_pow _ le)).dvd_iff
  by_cases eq:(p:ℤ)^a∣(y:ℤ)-x
  · rw [mod_nat.mp eq,sub_self,sub_self]
    have K:wt a d s 0 0=0:=by
      apply sum_eq_zero
      intro i _
      exact ite_eq_right (fun P=>P.1.2 (dvd_zero _))
    rw [K]
    apply sum_eq_zero
    intro j _
    apply ite_eq_right
    rintro ⟨E,M⟩
    have aj:a≤j:=le_of_not_gt (fun h=>E.2 ((pow_dvd_pow _ h).trans eq))
    exact no_deep N E ((pow_dvd_pow _ (by omega:j+1+d≤j+b)).trans (deep b L aj E.1)) M
  obtain ⟨j,hj,E⟩:=order_below eq
  have Q:Exact p j ((↑(y%p^a):ℤ)-↑(x%p^a)):=⟨(J hj.le).mp E.1,mt (J hj).mpr E.2⟩
  rw [wt_exact s d (by omega:j<a+k) E,wt_exact s d hj Q]
  have A:=((leading (w:=w) (d:=b) (z:=z) (p:=p) (a:=a) y).sub (leading (z:=z) (w:=w) x)).of_dvd
    (pow_dvd_pow _ (by omega:j+1+d≤a+b))
  have B:=((firstInput p a y).sub (firstInput p a x)).of_dvd (pow_dvd_pow _ hj)
  have C: (p:ℤ)^d*s.val*(y-x) ≡ (p:ℤ)^d*s.val*((↑(y%p^a):ℤ)-↑(x%p^a))
       [ZMOD (p:ℤ)^(j+1+d)]:=by
    rw [mul_assoc,mul_assoc ((p:ℤ)^d),pow_add _ (j+1),mul_comm _ ((p:ℤ)^d)]
    exact (B.mul_left (s.val:ℤ)).mul_left'
  exact if_congr ⟨fun T=>A.symm.trans ((Int.ModEq.trans T C)),fun T=>A.trans
    ((Int.ModEq.trans T C.symm))⟩ rfl rfl

#print axioms joined_weight

end Chain

end Torus
