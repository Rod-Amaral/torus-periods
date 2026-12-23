import TorusFiveArborFocus
import TorusFiveWingAll
import TorusFiveWingSigned
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

/-- Three extra exclusions when the ancestor levels change the capacities. -/
theorem extra16 : Tested (1793,1793,1953) 1 6 0:=by decide +kernel
theorem extra18 : Tested (1792,1792,1952) 1 6 0:=by decide +kernel
theorem extra19 : Tested (1792,1952,1952) 1 5 0:=by decide +kernel

/-- Only use restrictions independent of the number of remaining digits. -/
def cuts (n:ℕ) : List Vec :=
   match n with
   | 13 => [(2,4,9),(2,7,5),(4,6,5)]
   | 16 => [(1,5,3),(1,6,0)]
   | 17 => [(1,5,0),(0,4,6),(1,1,3)]
   | 18 => [(1,5,3),(5,5,0),(1,6,0)]
   | 19 => [(1,1,4),(1,5,0)]
   | _ => blocksAt n

def Indexed (l:Book):Prop :=
  ∀e∈l,∀d∈cuts e.2,Tested e.1 d.1 d.2.1 d.2.2

theorem appendCut {s:Vec} {n:ℕ} {l:Book}
    (H:∀d∈cuts n,Tested s d.1 d.2.1 d.2.2) (T:Indexed l):
    Indexed ((s,n)::l):=by
  intro e E
  rcases List.mem_cons.mp E with rfl|W
  · exact H
  exact T e W

#print axioms extra16
#print axioms extra18
#print axioms extra19

end Torus.Pencil.Fuse.Arbor
