import TorusFiveArborLevelDivisor
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem strictlyHalf (odd:2<p) (H:Lip p z) (le:d≤a)
    (Q:p^a≤2*load (a+1) d r z x):
    p^a+p^(a-d)≤2*load (a+1) d r z x:=by
  obtain ⟨k,E⟩:=load_divisor H r a d x
  have K:p^a=p^(a-d)*p^d:=by rw [←pow_add,Nat.sub_add_cancel le]
  rw [E,mul_left_comm,K] at Q ⊢
  have A:0<p^(a-d):=Nat.pow_pos (prime p).pos
  have B:=Nat.le_of_mul_le_mul_left Q A
  have R:Odd (p^d):=((prime p).odd_of_ne_two (by omega)).pow
  obtain ⟨l,C⟩:=R
  rw [←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by omega)

theorem roundedDirections (odd:2<p) (N:s≠0) (room:D<B) (H:Feasible p (B+1) n z)
    (tight:n≤heightIndex p (B+1-D)+2*D):
    ∃x<p^(B+1),p^B+p^(B-D)≤2*load (B+1) D s z x:=by
  obtain ⟨x,hx,L⟩:=allDirections N room H tight
  exact ⟨x,hx,strictlyHalf odd H.lip room.le L⟩

#print axioms roundedDirections

end Depth

end Torus.Pencil.Arbor
