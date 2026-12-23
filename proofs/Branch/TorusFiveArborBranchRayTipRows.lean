import TorusFiveArborBranchRayTipSelect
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

theorem widths (X:x<27) (i l:F):put i (put l x)<3^5:=
  put_lt i (put_lt l (show x<3^3 from X))

theorem Case.row_clear (G:Case z f A B)
    (Q:81<row 4 f A i) (Y:y<3^5) (C:f (put i y)=A)
    (R:r≠0) (W:0<cross 5 4 r z i y):
    PartialPrefix 3 5 4 (child z i) (f ∘ put i) A:=by
  obtain ⟨l,u,U,rfl⟩:=breakdown Y
  obtain ⟨h,x,X,rfl⟩:=breakdown U
  have K:=row_gain G.grid Q
  apply clear (G.grid.down i).good.lip K.share (K.down l).share U C
  have P:=G.safe i l h x X C Q
  rcases P with P|P
  · intro s S
    have :=P _ S
    unfold Tip.outside at this
    omega
  have :=P _ R
  unfold Tip.outside at this
  omega

theorem Peak.first (P:Peak f A i l h x) (G:Case z f A B):
    cross 5 4 1 z i (put l (put h x)) + cross 5 4 2 z i (put l (put h x)) ≤81 ∧
    ((81<row 4 f A (i+1) ∧ 81<row 4 f A (i-1))→
    cross 5 4 1 z i (put l (put h x)) + cross 5 4 2 z i (put l (put h x)) =0):=by
  have U (r:F) (R:r≠0):cross 5 4 r z i (put l (put h x))≤81:=by
    have :=((P.law G).1 _ R).2
    unfold Tip.outside at this
    omega
  have Z (o:F) (K:81<row 4 f A o):toll 5 4 z i (put l (put h x)) o=0:=
    toll_zero G.grid.good.lip G.grid.tint (i:=i) (widths P.inside l h) P.color (by decide)
      U K (fun _ Y C _ R W=>G.row_clear K Y C R W)
  have L (o:F):toll 5 4 z i (put l (put h x)) o≤81:=
    toll_bound G.grid.good.lip G.grid.tint (i:=i) (widths P.inside l h) P.color (by decide)
      U (fun K _ Y C _ R W=>G.row_clear K Y C R W)
  rw [toll_sum]
  exact ⟨peel (L _) (L _) (Z _) (Z _) (P.siblings G).1,fun W=>by
    rw [Z _ W.1,Z _ W.2,add_zero]⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
