import TorusFiveArborBranchRayDominate
namespace Torus.Pencil.Arbor.Depth.BranchRay
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}

abbrev localf (f:ℕ→F) (i l:F):= (f ∘ put i) ∘ put l
abbrev localz (z:ℕ→ℤ) (i l:F):=child (child z i) l

def count27 (f:ℕ→F) (A i l h:F):ℕ:=
  groupSize 3 3 (localf f i l ∘ put h) A

def Ceiling (f:ℕ→F) (A:F) (q:ℕ):Prop :=
  ∀i l h:F,count27 f A i l h≤q

theorem Grid.initial (G:Grid 5 14 z f A B):Ceiling f A 18:=
  fun i l h=>(((G.mixed.down i).down l).down h).count.2

theorem Grid.cell (G:Grid 5 14 z f A B) (i l:F):
    Grid 3 12 (localz z i l) (localf f i l) A B:=
  (G.down i).down l

theorem total27 (f:ℕ→F) (A i l:F):
    weight 4 f A i l=count27 f A i l 0+count27 f A i l 1+count27 f A i l 2:=by
  unfold weight
  rw [sizes,sum3]
  rfl

theorem Ceiling.upper (K:Ceiling f A q) (i l:F):weight 4 f A i l≤3*q:=by
  rw [total27]
  have :=K i l 0
  have :=K i l 1
  have :=K i l 2
  omega

theorem Ceiling.equal (K:Ceiling f A q) (H:3*q≤weight 4 f A i l)
    (h:F):count27 f A i l h=q:=by
  rw [total27] at H
  have :=K i l 0
  have :=K i l 1
  have :=K i l 2
  rcases (show ∀h:F,h=0 ∨ h=1 ∨ h=2 by decide) h with rfl|rfl|rfl <;> omega

theorem Grid.branch_margin (G:Grid 5 14 z f A B) (K:Ceiling f A q)
    (Q:q<18) (i l h:F):
    Margin 2 6 (child (localz z i l) h) (localf f i l ∘ put h) A:=by
  have V:∀i l:F,weight 4 f A i l<3*18:=by
    intro i l
    have :=K.upper i l
    omega
  apply (G.cell_margin V i l).down (G.cell i l) le_rfl _ h
  exact fun e=>(K i l e).trans_lt Q
end Torus.Pencil.Arbor.Depth.BranchRay
