import TorusFiveArborChainWeight
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

open Torus.Pencil.Arbor.Depth
variable {D:ℕ}

theorem joined_load (N:s≠0) (L:Lip p w) (bd:d<b) (x:ℕ):
    load (a+k) d s (join p a b z w) x=p^k*load a d s z (x%p^a):=by
  simp only [load,joined_weight N L bd,pow_add]
  exact sum_copies (q:=p^a) (fun y=>wt a d s ((y:ℤ)-↑(x%p^a))
    (z y-z (x%p^a))) (p^k)

theorem reserved (H:Feasible p (a+1) (a+1+d+1) z)
    (S:Short p (a+1) (d+1) z) (N:s≠0) (low:D≤d) (pos:0<k)
    (room:D<a+k) (cost:a+1+d+1+heightIndex p k≤heightIndex p (a+1+k-D)+2*D):
    ∃x<p^(a+1),p^a≤2*load (a+1) D s z x:=by
  obtain ⟨w,T⟩:=attained p pos
  have K:=index_le p pos
  obtain ⟨b,e⟩:=Nat.exists_eq_succ_of_ne_zero (show heightIndex p k≠0 by omega)
  rw [e] at T K cost
  have P:=prepend H S T K
  rw [show a+1+k=a+k+1 by omega] at P cost
  obtain ⟨x,_,W⟩:=allDirections N room P (by omega)
  rw [show a+k+1=a+1+k by omega,joined_load N T.lip (by omega:D<d+1),
      pow_add,mul_comm (p^a),mul_left_comm 2] at W
  exact ⟨_,Nat.mod_lt x (Nat.pow_pos (prime p).pos),Nat.le_of_mul_le_mul_left W
    (Nat.pow_pos (prime p).pos)⟩

theorem guaranteed (odd:2<p) (inside:D≤a) (H:Feasible p (a+1) (a+1+d+1) z)
    (S:Short p (a+1) (d+1) z) (N:s≠0) (low:D≤d) (pos:0<k)
    (room:D<a+k) (cost:a+1+d+1+heightIndex p k≤heightIndex p (a+1+k-D)+2*D):
    ∃x<p^(a+1),p^a+p^(a-D)≤2*load (a+1) D s z x:=by
  obtain ⟨x,hx,L⟩:=reserved H S N low pos room cost
  exact ⟨x,hx,strictlyHalf odd H.lip inside L⟩

#print axioms reserved
#print axioms guaranteed

end Chain

end Torus
