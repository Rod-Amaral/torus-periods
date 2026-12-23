import TorusFiveArborPeaksScale
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Peaks
open scoped Classical
variable {w v:ℕ→ℤ} {m l₀:ℕ} {g:ℕ→ℕ}

theorem Reduction.roomAt (R:Reduction p a n D k z m w) (J:Room p a (D+d) z):
    Room p (a-k) d w:=by
  obtain ⟨r,N,L⟩:=J
  obtain ⟨u,hu,vals⟩:=R.data
  have I:Within p (a-k) D k z w u:=⟨hu,vals⟩
  refine ⟨r,N,?_⟩
  intro x hx
  have X:=I.lower r d hx
  have Y:=I.lt hx
  have E:k+(a-k+1)=a+1:=by have:=R.room;omega
  rw [E] at X Y
  have T:=lt_of_le_of_lt X (L _ Y)
  apply Nat.lt_of_mul_lt_mul_left (a:=p^k)
  rw [←pow_add,Nat.add_sub_of_le R.room]
  exact T

theorem weak_zero (H:Feasible p (a+1) n z) (L:Room p a 0 z):Weak p a 0 z:=by
  obtain ⟨r,N,T⟩:=L
  have E:=spare H.lip (limited H.free) N T
  refine ⟨r,N,fun i h=>?_⟩
  rw [E _ h r (mem_units.mpr N),mul_zero]
  exact Nat.pow_pos (prime p).pos

def Pass (p a:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (g:ℕ→ℕ) (i:ℕ):Prop:=
  Weak p a i z ∨ (0< i ∧ g (i-1)=0 ∧ Room p a i z)

theorem Reduction.pass (R:Reduction p a n D k z m w) (P:Pass p a z g (D+d)):
    Pass p (a-k) w (fun x=>g (D+x)) d:=by
  rcases P with A|⟨_,L,M⟩
  · exact .inl (R.later d A)
  have U:=R.roomAt M
  by_cases e:d=0
  · subst d;exact .inl (weak_zero R.graph U)
  exact .inr ⟨by omega,by rw [show D+d-1=D+(d-1) by omega] at L;exact L,U⟩

#print axioms Reduction.pass

end Peaks

end Depth

end Torus.Pencil.Arbor
