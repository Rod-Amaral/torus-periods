import TorusFiveArborBranchRayTipCase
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

structure Peak (f:ℕ→F) (A i l h:F) (x:ℕ) : Prop where
  inside:x<27
  color:f (vertex i l h x)=A
  top:∀o:F,row 4 f A o≤row 4 f A i
  high:135≤row 4 f A i
  twin:54≤weight 4 f A i l

theorem Case.select (G:Case z f A B):
    ∃i l h:F,∃x:ℕ,Peak f A i l h x:=by
  obtain ⟨i,_,W⟩:=exists_max_image (univ:Finset (ZMod 3)) (row 4 f A) univ_nonempty
  have E (o:F):row 4 f A o≤row 4 f A i:=W _ (mem_univ o)
  have L:groupSize 3 6 f A=row 4 f A 0+row 4 f A 1+row 4 f A 2:=by
    rw [sizes,sum3];rfl
  have H:135≤row 4 f A i:=by
    have :=E 0
    have :=E 1
    have :=E 2
    have :=row_count G.grid i
    have :=G.many
    omega
  have Q:∃l:F,54≤weight 4 f A i l:=by
    by_contra! R
    have Q (l:F):weight 4 f A i l=27:=by have :=col_count G.grid i l; have :=R l;omega
    have P:row 4 f A i=weight 4 f A i 0+weight 4 f A i 1+weight 4 f A i 2:=by
      unfold row weight
      rw [sizes,sum3]
    rw [Q,Q,Q] at P
    omega
  obtain ⟨l,Y⟩:=Q
  obtain ⟨u,U,C⟩:=((G.grid.split.down i).down l).find
  obtain ⟨h,x,X,rfl⟩:=breakdown (p:=3) (a:=3) U
  exact ⟨i,l,h,x,X,C,E,H,Y⟩

theorem Peak.law (P:Peak f A i l h x) (G:Case z f A B):TipLight z i l h x:=
  (G.strong i l h x P.inside P.color P.high P.twin).1

theorem Peak.siblings (P:Peak f A i l h x) (G:Case z f A B):
    (81<row 4 f A (i+1) ∨ 81<row 4 f A (i-1)) ∧
    (27<weight 4 f A i (l+1) ∨ 27<weight 4 f A i (l-1)) ∧
    ((81<row 4 f A (i+1) ∧ 81<row 4 f A (i-1)) ∨
      (27<weight 4 f A i (l+1) ∧ 27<weight 4 f A i (l-1))):=by
  have K:groupSize 3 6 f A=row 4 f A i+(row 4 f A (i+1)+row 4 f A (i-1)):=
    row_sum 5 f A (i:=i) (by decide:(0:F)≠1)
  have V:row 4 f A i=weight 4 f A i l+(weight 4 f A i (l+1)+weight 4 f A i (l-1)):=
    row_sum 4 (f ∘ put i) A (i:=l) (by decide:(0:F)≠1)
  have :=G.many
  have :=P.top (i+1)
  have :=P.top (i-1)
  have :=col_count G.grid i l
  have :=col_count G.grid i (l+1)
  have :=col_count G.grid i (l-1)
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
