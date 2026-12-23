import TorusFiveArborPool
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

def bars : List (Vec × Vec) :=
   [((1782,1782,3557),(5,9,17)),
    ((1782,1782,3557),(6,7,17)),
    ((1786,3558,3558),(5,9,18)),
    ((1782,1798,3557),(5,9,17)),
    ((1782,1958,3557),(5,9,17)),
    ((3562,3562,3562),(3,9,19)),
    ((3562,3562,3562),(4,7,19)),
    ((1798,1798,3557),(5,9,17)),
    ((1781,1957,1957),(5,9,17)),
    ((1797,1797,1957),(5,9,17)),
    ((1797,1957,1957),(5,9,17))]

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

theorem bar0 : barred (1782,1782,3557) 5 9 17:=by decide +kernel
theorem bar1 : barred (1782,1782,3557) 6 7 17:=by decide +kernel
theorem bar2 : barred (1786,3558,3558) 5 9 18:=by decide +kernel
theorem bar3 : barred (1782,1798,3557) 5 9 17:=by decide +kernel
theorem bar4 : barred (1782,1958,3557) 5 9 17:=by decide +kernel
theorem bar5 : barred (3562,3562,3562) 3 9 19:=by decide +kernel
theorem bar6 : barred (3562,3562,3562) 4 7 19:=by decide +kernel
theorem bar7 : barred (1798,1798,3557) 5 9 17:=by decide +kernel
theorem bar8 : barred (1781,1957,1957) 5 9 17:=by decide +kernel
theorem bar9 : barred (1797,1797,1957) 5 9 17:=by decide +kernel
theorem bar10 : barred (1797,1957,1957) 5 9 17:=by decide +kernel

theorem barsSound : ∀a∈bars,barred a.1 a.2.1 a.2.2.1 a.2.2.2:=by
  intro a A
  simp only [bars,List.mem_cons,List.not_mem_nil,or_false] at A
  rcases A with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bar0
  · exact bar1
  · exact bar2
  · exact bar3
  · exact bar4
  · exact bar5
  · exact bar6
  · exact bar7
  · exact bar8
  · exact bar9
  · exact bar10

#print axioms barsSound

end Torus.Pencil.Fuse.Arbor
