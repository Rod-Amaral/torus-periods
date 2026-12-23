import TorusFiveArborBranchRayFernRaise
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}


structure Ledger (a:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (D:Quorum.Poll):Prop where
  model:Quorum.Model a f D
  above:Above (3^a) D
  fit:∀A:F,D.win A<3^a → Fit a (a+1) z f A

theorem Ledger.most (G:Ledger a z f D₀) (A:F):D₀.win A≤3^a:=
  (G.model.scale.small _).trans (G.model.scale.room _)

def Rows (a:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (L:F→Quorum.Poll):Prop:=
  ∀i:F,Ledger a (child z i) (f ∘ put i) (L i)

theorem Rows.closed (G:Rows a z f L) (H:Feasible 3 (a+2) n z)
    (T:Tint 3 (a+2) (a+1) z f)
    (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (X:(L i).win A=3^a) (D:0<(L l).win B) (E:0<(L h).seen C):False:=by
  obtain ⟨r,R,P,Q⟩:=Lens.different3 h i l C A B J K I Y.symm Z O.symm
  obtain ⟨x,W⟩:=((G h).model.seen C).point E
  have V₁:=T.count (i:=h) W.1 W.2.1 J P
  have V₂:=T.count (i:=h) W.1 W.2.1 K Q
  have P₁:=load_any (d:=a+1) H.free (put_lt h W.1) R
  rw [load_step H.lip] at P₁
  have V₃:mass 3 (a+1) (a+1) z h x r i+mass 3 (a+1) (a+1) z h x r l≤
      cross (a+1) (a+1) r z h x:=by
    unfold cross
    rw [Braid.row _ I J K]
    exact Nat.le_add_right _ _
  rw [(G i).model.count,X,(G i).model.scale.one X] at V₁
  rw [(G l).model.count] at V₂
  rw [pow_succ'] at P₁
  have :=(G l).above B D
  omega

theorem Rows.limits (G:Rows a z f L) (H:Feasible 3 (a+2) n z)
    (T:Tint 3 (a+2) (a+1) z f):Limits (3^a) L:=by
  refine ⟨fun i=>(G i).model.scale,fun i=>(G i).above,?_,?_⟩
  · intro i l h A B C I J K O Y Z P
    have D:=(G i).most A
    have E:=(G l).most B
    by_cases X:(L i).win A=3^a
    · by_contra! R;exact G.closed H T I J K O Y Z X (by omega) P
    by_cases U:(L l).win B=3^a
    · by_contra! R;exact G.closed H T I.symm K J O.symm Z Y U (by omega) P
    obtain ⟨x,V⟩:=((G h).model.seen C).point P
    exact second H T (((G i).fit A (by omega)).strong H.lip) (((G l).fit B (by omega)).strong H.lip)
      J.symm K.symm I Y.symm Z.symm O V ((G i).model.win A) ((G l).model.win B)
  intro i l h A B C I J K O Y Z P X U
  exact first H T (((G i).fit A (by omega)).strong H.lip) (((G l).fit B (by omega)).strong H.lip)
    I J K O Y Z ((G i).model.win A) ((G l).model.win B) ((G h).model.seen C) U P

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
