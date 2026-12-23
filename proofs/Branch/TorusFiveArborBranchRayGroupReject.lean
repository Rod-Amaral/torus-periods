import TorusFiveArborBranchRayGroupSmall
namespace Torus.Pencil.Arbor.Depth.BranchRay.Groups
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

theorem Band.row_min (G:Band 4 6 z f A B) (J:Ceiling f B q) (i:F):
    243≤row 4 f A i+9*q:=by
  have K:row 4 f B i=weight 4 f B i 0+weight 4 f B i 1+weight 4 f B i 2:=by
    unfold row weight
    rw [sizes,sum3]
  have :=J.upper i 0
  have :=J.upper i 1
  have :=J.upper i 2
  have E:row 4 f A i+row 4 f B i=243:=(G.binary.down i).total G.ne
  omega

theorem Band.lower_ceiling (G:Band 4 6 z f A B) (K:Ceiling f A (q+1))
    (J:Ceiling f B (q+1)) (Q:13≤q):Ceiling f A q:=by
  intro i l h
  have H:=K i l h
  by_contra! L
  have E:count27 f A i l h=q+1:=by omega
  have Q₁:14≤q+1:=by omega
  have P:=G.peak_share K Q₁ E
  have D₁:=G.peak_min K J Q₁ E
  have W:=G.half K Q₁ E P
  obtain ⟨x,X,C,_,U⟩:=G.active_price K Q₁ E P
  have D₂:=U (by omega)
  have D₃:=(G.envelope P X C).1
  have :=G.row_min J (i+(B-A))
  have :=G.row_min J (i-(B-A))
  have V:count27 f A i l h≤18:=G.initial i l h
  omega

theorem Band.reject (G:Band 4 6 z f A B):False:=by
  suffices U:∀q:ℕ,13≤q → Ceiling f A q → Ceiling f B q → False from
    U 18 (by decide) G.initial G.swap.initial
  intro q Q
  induction q,Q using Nat.le_induction with
  | base=>
    intro K J
    have :=K 0 0 0
    have :=J 0 0 0
    have :=G.balance27 0 0 0
    omega
  | succ q Q ih=>
    intro K J
    exact ih (G.lower_ceiling K J Q) (G.swap.lower_ceiling J K Q)
end Torus.Pencil.Arbor.Depth.BranchRay.Groups
