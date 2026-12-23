import TorusFiveArborStretchBlock
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Flow
variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

/-- Sum of the nontrivial additive characters. All sums below are integral. -/
def psi (t:ZMod p):ℤ:=(if t=0 then (p:ℤ) else 0)-1

theorem zero :∑u:ZMod p,psi u=0:=by
  simp [psi,Finset.sum_sub_distrib,ZMod.card]

theorem vanish (t u:ZMod p) (U:u≠0):∑x:ZMod p,psi (t+x*u)=0:=by
  let e:ZMod p≃ZMod p:=
    { toFun := fun x=>t+x*u
      invFun := fun x=>(x-t)/u
      left_inv := fun x=>by simp [U]
      right_inv := fun x=>by simp [U] }
  exact (e.sum_comp psi).trans zero

theorem scalar (t u:ZMod p):
    ∑x:ZMod p,psi x*psi (t+x*u)=if u=0 then 0 else (p:ℤ)*psi t:=by
  by_cases U:u=0
  · subst u
    simp only [mul_zero,add_zero,←sum_mul,zero,zero_mul,ite_true]
  rw [ite_eq_right U]
  have B (x:ZMod p):psi x*psi (t+x*u)=
      (if x=0 then (p:ℤ)*psi t else 0)-psi (t+x*u):=by
    by_cases J:x=0
    · subst x
      simp only [zero_mul,add_zero,ite_true]
      rw [show psi (0:ZMod p)=(p:ℤ)-1 by simp [psi]]
      ring
    rw [ite_eq_right J,show psi x= -1 by simp [psi,J]]
    ring
  simp only [B,sum_sub_distrib,vanish _ _ U,sub_zero]
  simp

/-- Average over translations along a direction. -/
theorem average [Fintype ι] (g:(ι→ZMod p)→ℤ) (v:ι→ZMod p):
    ∑x:ι→ZMod p,∑u:ZMod p,g (move x v u)=(p:ℤ)*∑x,g x:=by
  have K (u:ZMod p):∑x,g (move x v u)=∑x,g x:=
    Equiv.sum_comp (Equiv.addRight (fun i=>u*v i)) g
  rw [sum_comm]
  simp [K,ZMod.card]

#print axioms scalar
#print axioms average

end Flow

end Repair

end Torus.Compression
