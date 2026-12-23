import TorusFiveArborBranchRayGroupWeight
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

theorem Band.half (G:Band 4 6 z f A B) (K:Ceiling f A q)
    (Q:14≤q) (E:count27 f A i l h=q)
    (P:PartialPrefix 3 4 6 (localz z i l) (localf f i l) A):weight 4 f A i l≤40:=by
  obtain ⟨x,X,C,D₁,_⟩:=G.active_price K Q E P
  obtain ⟨U,V⟩:=G.envelope P X C
  have H:=G.spread
  have :=(H.row_bounds (i+(B-A))).1
  have :=(H.row_bounds (i-(B-A))).1
  have :=H.other_bound i l
  unfold residual at V
  split_ifs at V <;> omega

theorem Band.peak_share (G:Band 4 6 z f A B) (K:Ceiling f A q)
    (Q:14≤q) (E:count27 f A i l h=q):
    PartialPrefix 3 4 6 (localz z i l) (localf f i l) A:=by
  have H:=G.cell i l
  have W:∀i l:F,weight 4 f A i l<3*q:=by
    intro i l
    by_contra! V
    have :=G.half K Q (K.equal V 0) (G.all_share K Q V)
    omega
  have M:=G.cell_margin W i l
  exact M.dominate H.good.lip H.tint (by decide) (G.peak27 K Q E).1 E.ge (by omega)

theorem Band.balance27 (G:Band 4 6 z f A B) (i l h:F):
    count27 f A i l h+count27 f B i l h=27:=
  ((G.cell i l).binary.down h).total G.ne

theorem Band.peak_min (G:Band 4 6 z f A B) (K:Ceiling f A q)
    (J:Ceiling f B q) (Q:14≤q) (E:count27 f A i l h=q):
    56≤weight 4 f A i l + q:=by
  have P:=G.half K Q E (G.peak_share K Q E)
  have D₁:weight 4 f A i l+weight 4 f B i l=81:=(G.cell i l).binary.total G.ne
  have W (u:F):28≤count27 f A i l u+q:=by
    have H:=G.balance27 i l u
    have V:=J i l u
    by_contra! R
    have E₁:count27 f B i l u=q:=by omega
    have :=G.swap.half J Q E₁ (G.swap.peak_share J Q E₁)
    omega
  have :=W 0
  have :=W 1
  have :=W 2
  rw [total27] at P ⊢
  rcases (show ∀h:F,h=0 ∨ h=1 ∨ h=2 by decide) h with rfl|rfl|rfl <;> omega
end Torus.Pencil.Arbor.Depth.BranchRay.Groups
