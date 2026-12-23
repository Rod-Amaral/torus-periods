import TorusFiveArborBranchRayGroupProbe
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

theorem Band.spread (G:Band 4 6 z f A B):Spread f A:=by
  intro i l
  have K:=G.cell i l
  have V:=K.right.lower K.binary G.ne
  have P:=K.left.total
  unfold weight localf at *
  norm_num at V P
  omega

theorem Band.all_share (G:Band 4 6 z f A B) (K:Ceiling f A q)
    (Q:14≤q) (E:3*q≤weight 4 f A i l):
    PartialPrefix 3 4 6 (localz z i l) (localf f i l) A:=by
  apply (G.cell i l).toNode.merge (by decide)
  · intro h
    have :=K.equal E h
    change 27<2*count27 f A i l h
    omega
  exact fun h=>(G.peak27 K Q (K.equal E h)).1

theorem Band.active_price (G:Band 4 6 z f A B) (K:Ceiling f A q)
    (Q:14≤q) (E:count27 f A i l h=q)
    (P:PartialPrefix 3 4 6 (localz z i l) (localf f i l) A):
    ∃x<3^4,localf f i l x=A ∧
      weight 4 f A i l + 2*q + 39 ≤Duet.late 4 1 6 (localz z i l) x ∧
      (16≤q→weight 4 f A i l + 2*q + 45 ≤Duet.late 4 1 6 (localz z i l) x):=by
  obtain ⟨_,x,X,C,D₁,D₂⟩:=G.peak27 K Q E
  have D₃:=late_charge (G.cell i l).good.lip P (i:=h) X C 1
  refine ⟨put h x,put_lt h X,C,?_⟩
  unfold weight count27 localf at *
  norm_num at D₃
  omega

theorem Band.envelope (G:Band 4 6 z f A B)
    (K:PartialPrefix 3 4 6 (localz z i l) (localf f i l) A)
    (X:x<3^4) (C:localf f i l x=A):
    row 4 f A (i+(B-A))+row 4 f A (i-(B-A))+
      9*Duet.late 4 1 6 (localz z i l) x≤1215 ∧
    row 4 f A (i+(B-A))+row 4 f A (i-(B-A)) + 3*other 4 f A i l+
      9*Duet.late 4 1 6 (localz z i l) x≤1215+
      3*residual 4 (weight 4 f A i l) (row 4 f A (i+(B-A)))+
      3*residual 4 (weight 4 f A i l) (row 4 f A (i-(B-A))):=by
  have E:f (put i (put l x))=A:=C
  have W:=late_limit (b:=1) (D:=6) G.good rfl (put_lt i (put_lt l X))
  have D₁:=late_charge G.good.lip (agree_digit G.tint A) (i:=i) (put_lt l X) E 1
  rw [row_sum (i:=i) 5 f A (Ne.symm (sub_ne_zero.mpr G.ne.symm))] at D₁
  have F₁:=late_ge (Lip.sub G.good.lip i) l 4 x 1 6
  have Q:=total_charge (i:=i) (l:=l) (m:=4) (t:=4) (g:=f ∘ put i) G.good G.tint
    G.binary G.ne K X E C (fun j _=>G.spread.locate G.binary G.ne j) 1
  unfold row weight localz at *
  norm_num at W D₁ F₁ Q ⊢
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Groups
