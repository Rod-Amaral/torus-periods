import TorusFiveArborBranchProduct
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ZMod p} {q j:ℕ} {U R:ZMod p→Point}

open Torus.TwoRows
variable {c s l:ℕ}

namespace Branch
variable {h a₁ b₁ u₁ t₁:ℕ}

open scoped Nat
variable {r:ℕ}

def slots (c m n:ℕ):ℕ:=m*∏q∈m.primeFactors,(n.factorization q+1)*c

theorem step (Q:q.Prime) (A:0<a) (C:q.Coprime r) (n c:ℕ):
    slots c (q^a*r) n=((n.factorization q+1)*(c*q^a))*slots c r (ordCompl[q] n):=by
  have E:∏t∈r.primeFactors,(n.factorization t+1)*c=
      ∏t∈r.primeFactors,((ordCompl[q] n).factorization t+1)*c:=by
    apply prod_congr rfl
    intro t I
    have T:t≠q:=by
      intro G
      subst t
      exact Q.coprime_iff_not_dvd.mp C (Nat.mem_primeFactors.mp I).2.1
    rw [Nat.factorization_ordCompl,Finsupp.erase_ne T]
  have V:=(C.pow_left a).disjoint_primeFactors
  unfold slots
  rw [(C.pow_left a).primeFactors_mul,prod_union V,Nat.primeFactors_prime_pow A.ne' Q,
    prod_singleton,E]
  ring

theorem divide (Q:q.Prime) (C:q.Coprime r) (N:0<n) (a:ℕ):
    (q^a*q^n.factorization q).Coprime (r*ordCompl[q] n) ∧
    q^n.factorization q*ordCompl[q] n=n:=by
  have R:=C.mul_right (Nat.coprime_ordCompl Q N.ne')
  exact ⟨(R.pow_left a).mul_left (R.pow_left _),by rw [mul_comm];exact Nat.div_mul_cancel (Nat.ordProj_dvd n q)⟩

theorem factors (M:1<m):
    ∃q a r:ℕ,q.Prime ∧ 0<a ∧ 0<r ∧ q.Coprime r ∧ q^a*r=m ∧
      m.primeFactors.card=r.primeFactors.card+1:=by
  obtain ⟨q,a,r,Q,A,R,C,E,K⟩:=Projection.Box.Cycle.Pattern.take_prime
    (card_pos.mpr (Nat.nonempty_primeFactors.mpr M))
  exact ⟨q,a,r,Q,A,R,C.of_dvd_left (dvd_pow_self _ A.ne'),E,K⟩

#print axioms step
#print axioms divide

end Branch

end
end Torus.Mirror.Spin.Mixing
