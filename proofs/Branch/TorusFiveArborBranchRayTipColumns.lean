import TorusFiveArborBranchRayTipAvoid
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

theorem column_gain (G:World 3 2 14 3 z f A B) (i l:F):
    Gain 4 3 (localz z i l) (localf f i l) A:=by
  have P:=Shelter.root 5 2 z f A
  have V:=G.split.flip G.binary G.ne
  have Z:=P.shield.down (I:=i) G.good G.tint
    (Visible.of_common G.ne (fun j _=>(V.down j).find))
  obtain ⟨y,Y,C⟩:=(V.down (i+1)).find
  have O:=P.openAt.step (i:=i) G.good G.tint ⟨i+1,by simp,y,Y,fun E=>G.ne (E.symm.trans C)⟩
  have K:=G.down i
  have W:=Z.down (I:=l) K.good K.tint
    (Visible.of_common G.ne (fun j _=>((V.down i).down j).find))
  obtain ⟨v,U,D₁⟩:=((V.down i).down (l+1)).find
  have Q:=O.step (i:=l) K.good K.tint ⟨l+1,by simp,v,U,fun E=>G.ne (E.symm.trans D₁)⟩
  exact bottom W Q (K.good.restrict l) (K.tint.down K.good.lip l) ((K.split.down l).count)
    (by decide)

theorem any_tip (G:World 3 2 14 3 z f A B) (i l h:F) (x:ℕ) (X:x<27):
    ∃A:F,Gain 3 3 (tipz z i l h) (tipf f i l h) A ∧ Solid 3 3 (tipf f i l h) A:=by
  have Y:=put_lt i (widths X l h)
  rcases G.binary _ Y with C|C
  · exact ⟨A,(column_gain G i l).down h,tip_solid G X C⟩
  exact ⟨B,(column_gain G.swap i l).down h,tip_solid G.swap X C⟩

theorem tip_prefix (G:World 3 2 14 3 z f A B) (i l h:F):
    Prefix 3 3 3 (tipz z i l h):=by
  obtain ⟨a,K,S⟩:=any_tip G i l h 0 (by decide)
  intro x X y Y
  exact K.share _ X (S _ X) _ Y (S _ Y)

theorem tip_inner (G:World 3 2 14 3 z f A B) (i l h e:F):
    Prefix 3 2 3 (child (tipz z i l h) e):=by
  obtain ⟨a,K,S⟩:=any_tip G i l h 0 (by decide)
  intro x X y Y
  exact (K.down e).share _ X (S _ (put_lt e X)) _ Y (S _ (put_lt e Y))
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
