import TorusFiveArborReserveTipLight
import TorusFiveArborBranchRayTipToll
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tips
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
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.Tip
variable {J L H₀:ZMod 3}

abbrev vertex (i j h:F) (x:ℕ):=put i (put j (put h x))
abbrev tipz (z:ℕ→ℤ) (i j h:F):=child (localz z i j) h
abbrev tipf (f:ℕ→F) (i j h:F):=localf f i j ∘ put h

def Strong (z:ℕ→ℤ) (f:ℕ→F) (A:F) : Prop :=
  ∀i j h:F,∀x<27,f (vertex i j h x)=A→135≤row 4 f A i→54≤weight 4 f A i j→
    TipLight z i j h x ∧ ∀y<27,(3:ℤ)^4∣tipz z i j h y-tipz z i j h x

def Safe (z:ℕ→ℤ) (f:ℕ→F) (A:F) : Prop :=
  ∀i j h:F,∀x<27,f (vertex i j h x)=A→81<row 4 f A i→Avoid z i j h x

structure Case (z:ℕ→ℤ) (f:ℕ→F) (A B:F) : Prop where
  grid:World 3 2 14 3 z f A B
  many:378≤groupSize 3 6 f A
  strong:Strong z f A
  safe:Safe z f A

theorem col_count (G:World 3 2 14 3 z f A B) (i j:F):
    weight 4 f A i j=27 ∨ weight 4 f A i j=54:=
  (G.split.down i).down j

theorem row_count (G:World 3 2 14 3 z f A B) (i:F):
    row 4 f A i=81 ∨ row 4 f A i=108 ∨ row 4 f A i=135 ∨ row 4 f A i=162:=by
  have P:row 4 f A i=weight 4 f A i 0+weight 4 f A i 1+weight 4 f A i 2:=by
    unfold row weight
    rw [sizes,sum3]
  have :=col_count G i 0
  have :=col_count G i 1
  have :=col_count G i 2
  omega

theorem row_gain (G:World 3 2 14 3 z f A B) (Q:81<row 4 f A i):
    Gain 5 3 (child z i) (f ∘ put i) A:=
  (G.down i).nine Q (by decide)

theorem tip_solid (G:World 3 2 14 3 z f A B) (X:x<27)
    (C:f (vertex i l h x)=A):Solid 3 3 (tipf f i l h) A:=by
  have H:Lip 3 (child z i):=(G.down i).good.lip
  have T:=((G.down i).tint.down H l)
  have L:Lip 3 (localz z i l):=Lip.sub H l
  intro y Y
  change (localf f i l) (put h y)=A
  apply Eq.trans _ C
  apply Eq.symm
  have X₁:x<3^3:=X
  apply (T.diff (put_lt h X₁) (put_lt h Y)).mpr
  rw [dy L,pow_one]
  exact dvd_mul_right _ _
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
