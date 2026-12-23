import TorusFiveArborBranchRayLastFinish
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

variable {R:K→ℕ}


theorem priceLast (cap:Plan z (d+2) C) (h i:K) (p:ℤ) (u:K)
    (V:0<points (nextType z C h i p d u)) :
    let q:=addDigit p d u
    outside z h i q (d+1) 0+
      9*ask (nextType z C h i p d u) (roomAt z C h i q (d+1) 1) (roomAt z C h i q (d+1) 2)≤81:=by
  intro q
  rw [nextSize] at V
  have E:ActiveAt z h i q (d+1):=(active _ _ _ _ _).mpr V
  obtain ⟨S,P⟩:=gather cap h i q (by omega : d≤d+2)
  have D:=afterLast cap P E
  have J:=refines (p:=p) (u:=u) cap (by omega : d≤d+2) P
  have U (r:K):roomAt z C h i q (d+1) r≤3:=roomAt_le _ _ _ _ _ _ _
  have W:=(decrease J (U 1) (U 2)).2
  rw [quoteAt _ _ _ _ _ _ _ (U 1) (U 2)]
  omega
end Torus.Pencil.Fuse.Arbor
