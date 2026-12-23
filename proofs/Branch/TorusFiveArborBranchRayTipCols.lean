import TorusFiveArborBranchRayTipRows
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

theorem Case.col_clear (G:Case z f A B)
    (Q:135≤row 4 f A i) (J₁:27<weight 4 f A i l)
    (Y:y<3^4) (C:f (put i (put l y))=A):
    PartialPrefix 3 4 4 (localz z i l) (localf f i l) A:=by
  obtain ⟨h,x,X,rfl⟩:=breakdown Y
  have K:=(row_gain G.grid (i:=i) (by omega)).down l
  have L:Lip 3 (localz z i l):=Lip.sub (G.grid.down i).good.lip l
  apply clear L K.share (K.down h).share X C
  have E:54≤weight 4 f A i l:=by have :=col_count G.grid i l;omega
  have P:=(G.strong i l h x X C Q E).1
  intro r R
  have :=(P.1 _ R).1
  unfold Tip.outside at this
  unfold localz
  omega

theorem Peak.second (P:Peak f A i l h x) (G:Case z f A B):
    cross 4 4 1 (child z i) l (put h x) + cross 4 4 2 (child z i) l (put h x) ≤27 ∧
    ((27<weight 4 f A i (l+1) ∧ 27<weight 4 f A i (l-1))→
    cross 4 4 1 (child z i) l (put h x) + cross 4 4 2 (child z i) l (put h x) =0):=by
  have U (r:F) (R:r≠0):cross 4 4 r (child z i) l (put h x)≤27:=by
    have :=((P.law G).1 _ R).2
    unfold Tip.outside at this
    omega
  have Y:put h x<3^4:=put_lt h (show x<3^3 from P.inside)
  have D₁:=G.grid.down i
  have Z (o:F) (K:27<weight 4 f A i o):toll 4 4 (child z i) l (put h x) o=0:=
    toll_zero D₁.good.lip D₁.tint (i:=l) Y P.color (by decide)
      U K (fun _ V C _ _ _=>G.col_clear P.high K V C)
  have L (o:F):toll 4 4 (child z i) l (put h x) o≤27:=
    toll_bound D₁.good.lip D₁.tint (i:=l) Y P.color (by decide)
      U (fun K _ V C _ _ _=>G.col_clear P.high K V C)
  rw [toll_sum]
  exact ⟨peel (L _) (L _) (Z _) (Z _) (P.siblings G).2.1,fun W=>by
    rw [Z _ W.1,Z _ W.2,add_zero]⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
