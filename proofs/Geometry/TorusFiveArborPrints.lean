import TorusFiveArborPool
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

def around (f:K→ℕ) (u:K) : Vec := (f u,f (u+1),f (u-1))
def visible (v:Vec):Prop:=
   (v.2.1=0 ∨ 6≤v.2.1) ∧ v.2.1≤15 ∧ (v.2.2=0 ∨ 6≤v.2.2) ∧ v.2.2≤15
instance (v:Vec):Decidable (visible v):=by unfold visible;infer_instance

def records : List (Vec × Vec) :=
   [((3,12,12),(0,0,1776)),
    ((12,15,0),(1782,1782,3557)),
    ((12,0,15),(1782,1782,3557)),
    ((15,0,12),(1786,3558,3558)),
    ((15,12,0),(1786,3558,3558)),
    ((0,12,15),(0,0,0)),
    ((0,15,12),(0,0,0)),
    ((13,14,0),(1782,1798,3557)),
    ((13,0,14),(1782,1798,3557)),
    ((14,0,13),(1782,1958,3557)),
    ((14,13,0),(1782,1958,3557)),
    ((0,13,14),(0,0,0)),
    ((0,14,13),(0,0,0)),
    ((18,9,0),(3562,3562,3562)),
    ((18,0,9),(3562,3562,3562)),
    ((3,10,14),(0,0,1776)),
    ((3,14,10),(0,0,1776)),
    ((14,13,0),(1798,1798,3557)),
    ((14,0,13),(1798,1798,3557)),
    ((13,0,14),(1781,1957,1957)),
    ((13,14,0),(1781,1957,1957)),
    ((4,10,13),(0,0,1792)),
    ((4,13,10),(0,0,1792)),
    ((13,14,0),(1797,1797,1957)),
    ((13,0,14),(1797,1797,1957)),
    ((14,0,13),(1797,1957,1957)),
    ((14,13,0),(1797,1957,1957))]

def printsAt (M:Map') :Prop :=
    fitsRow M 9 9 30 id →
    ∀u:K,let v:=around (span (loadMap M)) u
    visible v → (v,profileOf M 9 9 u)∈records
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

instance (M:Map'):Decidable (printsAt M):=by unfold printsAt;infer_instance

theorem printTest : ∀a∈shortTwin,∀b∈shortTwin,∀c∈shortTwin,printsAt (trio a b c):=by
  decide +kernel

#print axioms printTest

end Torus.Pencil.Fuse.Arbor
