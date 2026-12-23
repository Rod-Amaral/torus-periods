import TorusFiveArborOrbitRayJetBound

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {D:Derivation K (Plane K) (Plane K)} {x y:Bool→K}
  {I:Type} [Fintype I] {w₀:I→Bool→K} {p r s:ℕ}

def along (F:Plane K):Derivation K (Plane K) (Plane K):=
  (pderiv true F) • pderiv false - (pderiv false F) • pderiv true

def jet (D:Derivation K (Plane K) (Plane K)) (n:ℕ) : Plane K→ₗ[K] Plane K:=
  D.toLinearMap^n

def Vanishes (D:Derivation K (Plane K) (Plane K)) (F:Plane K) (x:Bool→K) (r:ℕ):Prop:=
  ∀i<r,eval x (jet D i F)=0

theorem along_calc (F G:Plane K):
    along F G=pderiv true F*pderiv false G-pderiv false F*pderiv true G:=rfl

theorem annihilate (F:Plane K):along F F=0:=by rw [along_calc,mul_comm,sub_self]

theorem jet_zero (D:Derivation K (Plane K) (Plane K)) (F:Plane K):jet D 0 F=F:=rfl

theorem jet_succ (D:Derivation K (Plane K) (Plane K)) (n:ℕ) (F:Plane K):
    jet D (n+1) F= D (jet D n F):=by rw [jet,pow_succ'];rfl

theorem jet_shift (D:Derivation K (Plane K) (Plane K)) (n:ℕ) (F:Plane K):
    jet D (n+1) F=jet D n (D F):=by rw [jet,pow_succ];rfl

theorem Vanishes.lower (A:Vanishes D F x r) (h:s≤r):Vanishes D F x s:=
  fun i I=>A i (lt_of_lt_of_le I h)

theorem Vanishes.shift (A:Vanishes D F x (r+1)):Vanishes D (D F) x r:=by
  intro i hi
  rw [←jet_shift]
  exact A _ (by omega)

theorem Vanishes.leading (A:Vanishes D F x r) (G:Plane K):
    eval x (jet D r (F*G))=eval x (jet D r F)*eval x G:=by
  induction r generalizing F G with
  | zero=>simp [jet_zero]
  | succ r ih=>
    rw [jet_shift,jet_shift,D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm G,map_add,map_add,
      ih (A.lower (Nat.le_succ r)),ih A.shift,A r (by omega)]
    simp

theorem Vanishes.mul (A:Vanishes D F x r) (G:Plane K):Vanishes D (F*G) x r:=by
  intro i h
  rw [(A.lower (Nat.le_of_lt h)).leading,A i h,zero_mul]

theorem killed (E:D F=0) (n:ℕ) (G:Plane K):jet D n (F*G)=F*jet D n G:=by
  induction n with
  | zero=>simp [jet_zero]
  | succ n ih=>
    rw [jet_succ,jet_succ,ih,D.leibniz,smul_eq_mul,smul_eq_mul,E,mul_zero,add_zero]

end
end Torus.OrbitRay.Jet
