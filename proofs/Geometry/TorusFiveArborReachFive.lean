import TorusFiveArborReachGroups
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

theorem FourVary.more (H:Feasible 3 6 14 z) (P:FourVary z):DoubleFive z:=by
  obtain ⟨flat,i,l,N,V,U,p,A,R⟩:=P
  exact ⟨i,l,N,p,fiveRow H flat V N U A R,fiveRow H flat U N.symm V R A⟩

/-- Each selected row has at least five groups of 27 inputs agreeing through the fifth digit. -/
theorem five729 (H:Feasible 3 6 14 z):
    TwoBranches 5 z ∨ EightCells 4 z ∨ DoubleFive z:=by
  rcases live729 H with K|K|K
  · exact .inl K
  · exact .inr (.inl K)
  exact .inr (.inr (FourVary.more H K))

#print axioms five729

end Torus.Pencil.Trio.Reach
