import TorusFiveArborOrbitRayJetFlow

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {D:Derivation K (Plane K) (Plane K)} {x y:Bool→K}
  {I:Type} [Fintype I] {w₀:I→Bool→K} {p r s:ℕ}

theorem van_pow (D:Derivation K (Plane K) (Plane K)) (h:eval x F=0) (n:ℕ):
    Vanishes D (F^n) x n:=by
  induction n with
  | zero=>exact fun i hi=>by omega
  | succ n ih=>
    intro i hi
    cases i with
    | zero=>rw [jet_zero,map_pow,h];simp
    | succ i=>
      rw [jet_shift,D.leibniz_pow,Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul,
        mul_left_comm]
      exact ih.mul _ _ (by omega)

theorem lead_pow (h:eval x F=0) (D:Derivation K (Plane K) (Plane K)) (n:ℕ):
    eval x (jet D n (F^n))= (n.factorial:K)*eval x (D F)^n:=by
  induction n with
  | zero=>simp [jet_zero]
  | succ n ih=>
    rw [jet_shift,D.leibniz_pow,Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul,
      mul_left_comm,(van_pow D h n).leading,ih,map_mul,map_natCast,
      Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring

def Regular (D:Derivation K (Plane K) (Plane K)) (x:Bool→K):Prop:=
  ∃T:Plane K,eval x T=0 ∧ eval x (D T)≠0

theorem Regular.order [CharP K p] (A:Regular D x) (hr:r<p):
    ∃T:Plane K,Vanishes D T x r ∧ eval x (jet D r T)≠0:=by
  obtain ⟨T,U,V⟩:=A
  refine ⟨T^r,van_pow D U r,?_⟩
  rw [lead_pow U]
  apply mul_ne_zero _ (pow_ne_zero _ V)
  induction r with
  | zero=>simp
  | succ r ih=>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero (fun e=>hr.not_ge (Nat.le_of_dvd (by omega)
      ((CharP.cast_eq_zero_iff K p _).mp e))) (ih (by omega))

theorem frob_kill [CharP K p] (D:Derivation K (Plane K) (Plane K)) (F:Plane K):
    D (F^p)=0:=by
  rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,CharP.cast_eq_zero,zero_mul]

end
end Torus.OrbitRay.Jet
