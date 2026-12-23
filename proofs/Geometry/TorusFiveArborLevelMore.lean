import TorusFiveArborLevelScant
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

def Silent (p a t:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∀ x<p^(a+1),∀d<t,∀r:ZMod p,r≠0 → load (a+1) d r z x=0

theorem singleExtend (odd:2<p) (H:Feasible p (a+1) (a+1+(b+1)) z)
    (low:¬Vacant p a b 2 z) (le:D≤a+t) (td:t≤D) (N:s≠0)
    (L:Thin p a D s z) (C:Silent p a t z):Silent p a (D+1) z:=by
  induction t generalizing D b z with
  | zero=>exact noEarlyPair odd H low le N L
  | succ t ih=>
    have Q:Quiet p (a+1) z:=fun x hx r R=>C x hx 0 (Nat.succ_pos _) r (mem_units.mp R)
    cases b with
    | zero=>exact (low_impossible odd (H.cut Q)).elim
    | succ b=>
      obtain ⟨D,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show D≠0 by omega)
      have I:Silent p a t (Torus.Tree.cut p (a+1) z):=by
        intro x hx d hd r R
        rw [←shift_load H.lip Q d r hx]
        exact C x hx _ (by omega) r R
      have W:=ih (H.cut Q) (fun v=>low (v.up H.lip Q)) (by omega) (by omega) (L.shift H.lip Q) I
      rintro x hx (_|d) hd r U
      · exact Q x hx r (mem_units.mpr U)
      rw [shift_load H.lip Q d r hx]
      exact W x hx d (by omega) r U

theorem Stage.double (E:Stage p M₀ N₀ Z₀ A h D s b a (a+1+(B+1)) z)
    (odd:2<p) (N:s≠0) (k:b≤D) (pos:0<D)
    (le:D≤a+t) (td:t≤D) (C:Silent p a t z):Vacant p a B 2 z:=by
  by_contra v
  have K:=singleExtend odd E.good v le td N E.low C
  obtain ⟨D,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  apply E.reject (t:=0) (k:=D) (r:=s) (by omega) (by omega)
  · intro x hx y hy;rw [pow_zero];exact one_dvd _
  · exact N
  · exact fun x hx=>K x hx 0 (by omega) s N
  intro j hj
  exact ⟨s,N,fun x hx=>by rw [K x hx _ (by omega:0+1+j<D.succ+1) s N];exact Nat.pow_pos (prime p).pos⟩

#print axioms singleExtend
#print axioms Stage.double

end Depth

end Torus.Pencil.Arbor
