import TorusFiveArborBranchRayFull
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

theorem Grid.active_price (G:Grid 3 (n+2) z f A B)
    (Q:14≤groupSize 3 3 (f ∘ put h) A)
    (K:PartialPrefix 3 4 6 z f A)
    (Z:PartialPrefix 3 3 6 (child z h) (f ∘ put h) A):
    ∃x<3^4,f x=A ∧
      groupSize 3 4 f A + 2*groupSize 3 3 (f ∘ put h) A + 39 ≤Duet.late 4 1 6 z x ∧
      (16≤groupSize 3 3 (f ∘ put h) A→
        groupSize 3 4 f A + 2*groupSize 3 3 (f ∘ put h) A + 45 ≤Duet.late 4 1 6 z x):=by
  obtain ⟨e,E,U⟩:=(G.down h).peak9 Q
  obtain ⟨x,X,C,V⟩:=((G.down h).down e).nine_price E
  have K₁:=late_charge (G.down h).good.lip Z (i:=e) X C 1
  have K₂:=late_charge G.good.lip K (i:=h) (put_lt e X) C 1
  refine ⟨put h (put e x),put_lt _ (put_lt _ X),C,?_⟩
  norm_num at V K₁ K₂
  omega

theorem Grid.envelope (G:Grid 5 14 z f A B)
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
    G.binary G.ne K X E C (fun j _=>G.mixed.spread.locate G.binary G.ne j) 1
  unfold row weight localz at *
  norm_num at W D₁ F₁ Q ⊢
  omega
end Torus.Pencil.Arbor.Depth.BranchRay
