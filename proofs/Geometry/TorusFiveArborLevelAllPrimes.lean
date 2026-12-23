import TorusFiveArborLevelEvery
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem binaryEvery {r:ZMod 2} (N:r≠0) (room:D<B) (H:Feasible 2 (B+1) n z)
    (tight:n≤heightIndex 2 (B+1-D)+2*D):
    ∀x<2^(B+1),load (B+1) D r z x=2^B:=by
  intro x hx
  have E:heightIndex 2 (B+1-D)=2*(B+1-D)-1:=by
    rw [heightIndex,formula_binary _ (by omega),Nat.factorization_pow_self Nat.prime_two]
  obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show B≠0 by omega)
  let L (w:ℕ×ZMod 2):=load (b+1+1) w.1 w.2 z x
  have U (w) (hm:w∈Allowed 2 (b+1)):L w≤2^(b+1):=by
    rcases (allowed_iff.mp hm).2 with nr|d
    · exact load_any H.free hx nr
    exact top_limit H.free (by omega) hx _
  have K:(∑_w∈Allowed 2 (b+1),2^(b+1))≤∑w∈Allowed 2 (b+1),L w:=by
    rw [sum_const,smul_eq_mul,allowed_size (by omega)]
    simpa only [show 2-1=1 by decide,Nat.mul_one] using (atom_total H.lip (b+1) b x)
  exact (sum_eq_sum_iff_of_le U).mp (le_antisymm (sum_le_sum U) K)
    (D,r) (allowed_iff.mpr ⟨room,.inl N⟩)

/-- All primes, any eligible nonzero direction, and every height up
    to the original threshold. The witness may depend on the direction. -/
theorem allDirections (N:s≠0) (room:D<B) (H:Feasible p (B+1) n z)
    (tight:n≤heightIndex p (B+1-D)+2*D):
    ∃x<p^(B+1),p^B≤2*load (B+1) D s z x:=by
  by_cases e:p=2
  · subst p
    have X:=Nat.pow_pos (by decide:0<2) (n:=B+1)
    exact ⟨0,X,by rw [binaryEvery N room H tight 0 X];omega⟩
  have:= (prime p).two_le
  exact halfEvery (by omega) N room H tight

#print axioms binaryEvery
#print axioms allDirections

end Depth

end Torus.Pencil.Arbor
