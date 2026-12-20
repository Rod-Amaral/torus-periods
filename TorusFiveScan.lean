import TorusFiveLargePair

/-! A finite check of the frequencies of a third digit in five rows.
    Work in coordinates with a triple in the starting row. -/
namespace Torus.Five.Profile.Test
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def shortRows := opts.filter (fun r => entries.all (fun z => decide (r.get z < 5)))

def emptyV : V := ⟨0,0,0,0,0⟩
def sideV : V := ⟨2,1,2,0,0⟩

def totalV (r : V) := r.a+r.b+r.c+r.d+r.e

def numAt (r : V) (n : ℕ) :=
  (if n ≤ r.a then 1 else 0)+(if n ≤ r.b then 1 else 0)+(if n ≤ r.c then 1 else 0)+
  (if n ≤ r.d then 1 else 0)+(if n ≤ r.e then 1 else 0 : ℕ)

def crowdedV (r : V) := 3 ≤ numAt r 3 ∨ 2 ≤ numAt r 4
instance (r : V) : Decidable (crowdedV r) := by unfold crowdedV;infer_instance

def goodPair (p q : V) := 11 ≤ totalV p ∧ 8 ≤ totalV q ∧
  (crowdedV p ∨ crowdedV q ∨ (numAt p 2=5 ∧ numAt q 2=5))
instance (p q : V) : Decidable (goodPair p q) := by unfold goodPair;infer_instance

def column (r u v w z : V) (h : K) : V :=
  ⟨r.get h,u.get h,v.get h,w.get h,z.get h⟩

def win (r u v w z : V) :=
  let n := column r u v w z
  (entries.any fun h => decide (17 < totalV (n h))) ||
    (decide (r=one 3 ∧ u=sideV ∧ v=sideV ∧ w=sideV ∧ z=sideV)) ||
    (entries.any fun h => entries.any fun l => decide (h ≠ l) && decide (goodPair (n h) (n l)))

def scan (r : V) :=
  shortRows.all fun u => shortRows.all fun v =>
    !test r u v emptyV emptyV || shortRows.all fun w =>
      !test r u v w emptyV || shortRows.all fun z => !test r u v w z || win r u v w z

end Torus.Five.Profile.Test
