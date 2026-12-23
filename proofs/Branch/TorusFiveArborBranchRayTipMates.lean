import TorusFiveArborBranchRayTipCols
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

theorem Peak.mates (P:Peak f A i l h x) (G:Case z f A B) (r:F) (R:r≠0):
    cross 3 4 r (child (child z i) l) h x=0:=by
  have U:cross 3 4 r (child (child z i) l) h x≤9:=by
    have :=((P.law G).1 _ R).2
    unfold Tip.outside at this
    omega
  have K:=G.grid.down i
  have T:Tint 3 4 0 (localz z i l) (localf f i l):=K.tint.down K.good.lip l
  have L:Lip 3 (localz z i l):=Lip.sub K.good.lip l
  apply sum_eq_zero
  intro o _
  change mass 3 3 4 (localz z i l) h x r o=0
  by_contra D₁
  obtain ⟨J,y,Y,V⟩:=mass_witness (Nat.pos_of_ne_zero D₁)
  have C:=V.color T (show x<3^3 from P.inside) Y P.color (by decide)
  have Z:PartialPrefix 3 3 4 (tipz z i l o) (tipf f i l o) A:=by
    intro u U I w W _
    exact (G.strong i l o u U I P.high P.twin).2 w W
  have M:=V.all L J Y C Z
  have S:=tip_solid (i:=i) (l:=l) (h:=o) G.grid Y C
  have E:groupSize 3 3 (tipf f i l o) A=27:=by
    unfold groupSize
    rw [filter_eq_self.mpr,card_range]
    · decide
    exact fun _ R=> S _ (mem_range.mp R)
  have H:27≤cross 3 4 r (child (child z i) l) h x:=E.ge.trans M
  omega

theorem Case.reject (G:Case z f A B):False:=by
  obtain ⟨i,l,h,x,P⟩:=G.select
  have U:=(P.law G).2
  unfold Tip.outside at U
  rw [P.mates G 1 one_ne_zero,P.mates G 2 (by decide)] at U
  have R:=P.first G
  have C:=P.second G
  rcases (P.siblings G).2.2 with J|J
  · have :=R.2 J
    omega
  have :=C.2 J
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
