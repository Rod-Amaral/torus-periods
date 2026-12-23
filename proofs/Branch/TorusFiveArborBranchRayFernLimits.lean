import TorusFiveArborBranchRayFernFirst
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


def Above (N:ℕ) (D:Quorum.Poll):Prop:=∀u:F,0<D.win u → N<D.win u + D.seen u

structure Limits (N:ℕ) (L:F→Quorum.Poll):Prop where
  scale:∀i:F,Quorum.Scale N (L i)
  above:∀i:F,Above N (L i)
  last:∀i l h A B C:F,i≠l → i≠h → l≠h → A≠B → A≠C → B≠C →
    0<(L h).seen C → (L i).win A+(L l).win B≤N
  boundary:∀i l h A B C:F,i≠l → i≠h → l≠h → A≠B → A≠C → B≠C →
    0<(L i).win A → 0<(L l).win B → (L i).win A+(L l).win B=N →
      (L l).win B+(L h).seen C≤N

theorem Limits.strict (G:Limits N L) (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (X:0<(L i).win A) (U:0<(L l).win B) (V:0<(L h).win C):
    (L i).win A+(L l).win B<N:=by
  have E:=(G.scale h).small C
  have K₁:=G.last i l h A B C I J K O Y Z (by omega)
  by_contra! R
  have :=G.boundary i l h A B C I J K O Y Z X U (by omega)
  have :=G.boundary l i h B A C I.symm K J O.symm Z Y U X (by omega)
  have :=G.above h C V
  omega

theorem Limits.fork (G:Limits N L) (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (X:0<(L i).win A) (U:0<(L i).win B)
    (V:0<(L l).win A) (W:0<(L l).win B) (E:0<(L h).win C):False:=by
  have :=(G.scale i).pair O Y Z X U
  have :=(G.scale l).pair O Y Z V W
  have :=G.strict I J K O Y Z X W E
  have :=G.strict I J K O.symm Z Y U V E
  omega

theorem Limits.loop (G:Limits N L) (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (X:0<(L i).win A) (U:0<(L i).win B)
    (V:0<(L l).win A) (W:0<(L l).win C)
    (E:0<(L h).win B) (F₁:0<(L h).win C):False:=by
  have :=(G.scale i).pair O Y Z X U
  have :=(G.scale l).pair Y O Z.symm V W
  have :=(G.scale h).pair Z O.symm Y.symm E F₁
  have :=G.strict I J K Y O Z.symm X W E
  have :=G.strict I J K O.symm Z Y U V F₁
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
