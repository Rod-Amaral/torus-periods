import TorusFiveArborBranchRayLight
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

theorem Grid.balance27 (G:Grid 5 14 z f A B) (i l h:F):
    count27 f A i l h+count27 f B i l h=27:=
  ((G.cell i l).binary.down h).total G.ne

theorem Grid.balance81 (G:Grid 5 14 z f A B) (i l:F):
    weight 4 f A i l+weight 4 f B i l=81:=(G.cell i l).binary.total G.ne

theorem Grid.balance_row (G:Grid 5 14 z f A B) (i:F):
    row 4 f A i+row 4 f B i=243:=(G.binary.down i).total G.ne

theorem Grid.peak_min (G:Grid 5 14 z f A B) (K:Ceiling f A q)
    (J:Ceiling f B q) (Q:14≤q) (E:count27 f A i l h=q):
    56≤weight 4 f A i l + q:=by
  have P:=G.light K Q E
  have D₁:=G.balance81 i l
  have W (u:F):28≤count27 f A i l u+q:=by
    have H:=G.balance27 i l u
    have V:=J i l u
    by_contra! R
    have :=G.swap.light J Q (show count27 f B i l u=q by omega)
    omega
  have :=W 0
  have :=W 1
  have :=W 2
  rw [total27] at P ⊢
  rcases (show ∀h:F,h=0 ∨ h=1 ∨ h=2 by decide) h with rfl|rfl|rfl <;> omega

theorem Grid.row_min (G:Grid 5 14 z f A B) (J:Ceiling f B q) (i:F):
    243≤row 4 f A i+9*q:=by
  have K:row 4 f B i=weight 4 f B i 0+weight 4 f B i 1+weight 4 f B i 2:=by
    unfold row weight
    rw [sizes,sum3]
  have :=J.upper i 0
  have :=J.upper i 1
  have :=J.upper i 2
  have :=G.balance_row i
  omega

theorem Grid.no_peak (G:Grid 5 14 z f A B) (K:Ceiling f A q)
    (J:Ceiling f B q) (Q:14≤q) (E:count27 f A i l h=q):False:=by
  have P:=G.light K Q E
  have D₁:=G.peak_min K J Q E
  have W:16≤q:=by omega
  have H:=G.cell i l
  have V:14≤groupSize 3 3 (localf f i l ∘ put h) A:=Q.trans_eq E.symm
  have Z:=G.peak_share K Q E
  obtain ⟨x,X,C,_,U⟩:=H.active_price V Z (G.branch_share K Q E)
  have D₂:=U (W.trans_eq E.symm)
  change weight 4 f A i l + 2*count27 f A i l h+45≤Duet.late 4 1 6 (localz z i l) x at D₂
  have D₃:=(G.envelope Z X C).1
  have :=G.row_min J (i+(B-A))
  have :=G.row_min J (i-(B-A))
  have :=G.initial i l h
  omega
end Torus.Pencil.Arbor.Depth.BranchRay
