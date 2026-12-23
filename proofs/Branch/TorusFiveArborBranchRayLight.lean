import TorusFiveArborBranchRayPrice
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

theorem Grid.narrow (G:Grid 5 14 z f A B)
    (K:PartialPrefix 3 4 6 (localz z i l) (localf f i l) A)
    (X:x<3^4) (C:localf f i l x=A)
    (P:108≤Duet.late 4 1 6 (localz z i l) x):weight 4 f A i l≤40:=by
  obtain ⟨U,V⟩:=G.envelope K X C
  have H:=G.mixed.spread
  have :=(H.row_bounds (i+(B-A))).1
  have :=(H.row_bounds (i-(B-A))).1
  have :=H.other_bound i l
  unfold residual at V
  split_ifs at V <;> omega

theorem Grid.half (G:Grid 5 14 z f A B) (K:Ceiling f A q)
    (Q:14≤q) (E:count27 f A i l h=q)
    (P:PartialPrefix 3 4 6 (localz z i l) (localf f i l) A):weight 4 f A i l≤40:=by
  have H:=G.cell i l
  have V:14≤groupSize 3 3 (localf f i l ∘ put h) A:=Q.trans_eq E.symm
  obtain ⟨x,X,C,D₁,_⟩:=H.active_price V P (G.branch_share K Q E)
  by_contra! L
  have N:108≤Duet.late 4 1 6 (localz z i l) x:=by
    change 40<groupSize 3 4 (localf f i l) A at L
    omega
  exact L.not_ge (G.narrow P X C N)

theorem Grid.strict_cell (G:Grid 5 14 z f A B) (K:Ceiling f A q)
    (Q:14≤q) (i l:F):weight 4 f A i l<3*q:=by
  by_contra! V
  have :=G.half K Q (K.equal V 0) (G.all_share K Q V)
  omega

theorem Grid.peak_share (G:Grid 5 14 z f A B) (K:Ceiling f A q)
    (Q:14≤q) (E:count27 f A i l h=q):
    PartialPrefix 3 4 6 (localz z i l) (localf f i l) A:=by
  have H:=G.cell i l
  have M:=G.cell_margin (G.strict_cell K Q) i l
  exact M.dominate H.good.lip H.tint (by decide) (G.branch_share K Q E) E.ge (by omega)

theorem Grid.light (G:Grid 5 14 z f A B) (K:Ceiling f A q)
    (Q:14≤q) (E:count27 f A i l h=q):weight 4 f A i l≤40:=
  G.half K Q E (G.peak_share K Q E)
end Torus.Pencil.Arbor.Depth.BranchRay
