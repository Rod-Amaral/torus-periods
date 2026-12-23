import TorusFiveArborBranchRayEnvelope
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

def Spread (f:ℕ→F) (A:F) : Prop :=
  ∀i l:F, 27≤weight 4 f A i l ∧ weight 4 f A i l≤54

theorem Spread.row_bounds (S:Spread f A) (i:F):
    81≤row 4 f A i ∧ row 4 f A i≤162:=by
  have K:=row_sum (i:=0) 4 (f ∘ put i) A (by decide:(0:F)≠1)
  have :=S i 0
  have :=S i (0+1)
  have :=S i (0-1)
  unfold weight at *
  unfold row
  omega

theorem Spread.other_bound (S:Spread f A) (i l:F):
    54≤other 4 f A i l:=by
  have K:=row_sum (i:=l) 4 (f ∘ put i) A (by decide:(0:F)≠1)
  have :=S i (l+1)
  have :=S i (l-1)
  unfold other row weight at *
  omega

theorem Spread.locate (S:Spread f A) (V:Binary 6 f A B) (N:A≠B) (j:F):
    ∃y<3^5,f (put j y)=B:=by
  have K:=(V.down j).total N
  have P:=(S.row_bounds j).2
  unfold row at P
  have Q:0<groupSize 3 5 (f ∘ put j) B:=by norm_num at K P;omega
  unfold groupSize at Q
  obtain ⟨y,Y⟩:=card_pos.mp Q
  obtain ⟨Y,C⟩:=mem_filter.mp Y
  exact ⟨y,mem_range.mp Y,C⟩

theorem forty {a u v w:ℕ}
    (U:81≤u) (V:81≤v) (W:54≤w)
    (Q:u+v+9*Torus.PrimeBudget.cost 3 4 (a-1)≤1215)
    (E:u+v+3*w+9*Torus.PrimeBudget.cost 3 4 (a-1)≤
      1215+3*residual 4 a u +3*residual 4 a v):a≤40:=by
  by_contra! R
  have K:=Torus.PrimeBudget.monotone (by decide:0<3) 4 (show 40≤a-1 by omega)
  rw [show Torus.PrimeBudget.cost 3 4 40=108 by decide] at K
  unfold residual at E
  split_ifs at E <;> omega
end Torus.Pencil.Arbor.Depth.BranchRay
