import TorusFiveArborBranchRayLastPrice
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

variable {R:K→ℕ}


theorem lastRow (cap:Plan z (d+2) C) (h:K) (p:ℤ) :
    fitsRow (layout z C h p d)
      (avail z C h p (d+1) 1) (avail z C h p (d+1) 2) 27 id:=by
  intro i u H
  have E:ActiveAt z h i (augment p (d+1+1) u) (d+1):=by
    apply (active _ _ _ _ _).mpr
    exact lt_of_lt_of_eq H (nextSize z C h i p d u)
  unfold roomFor
  rw [layoutSize]
  refine ⟨(availableBeam cap (by omega) 1 (by decide) E).1,
    (availableBeam cap (by omega) 2 (by decide) E).1,?_⟩
  have T:=priceLast cap h i p u H
  dsimp only at T
  rw [show addDigit p d u=augment p (d+1+1) u from rfl,at_digit,nextRoom,nextRoom] at T
  unfold id layout
  rw [show d+1+1=d+2 from rfl] at T
  omega
end Torus.Pencil.Fuse.Arbor
