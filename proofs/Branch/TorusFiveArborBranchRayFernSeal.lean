import TorusFiveArborBranchRayFernLimits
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


theorem Limits.three (G:Limits N L) (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (X:0<(L i).win A) (U:0<(L i).win B)
    (V:0<(L l).win A) (W:0<(L l).win C):False:=by
  have E:=(G.scale h).mass
  rw [Braid.row _ O Y Z] at E
  have S:=(G.scale i).pair O Y Z X U
  have D₁:(L h).win A<N:=by
    by_cases D:(L h).win A=0
    · omega
    have :=G.strict J.symm K.symm I O Y Z (by omega) U W
    omega
  have D₂:(L h).win B<N:=by
    by_cases D:(L h).win B=0
    · omega
    have :=G.strict J.symm K.symm I O.symm Z Y (by omega) X W
    omega
  have D₃:(L h).win C<N:=by
    by_cases D:(L h).win C=0
    · omega
    have :=G.strict J.symm K.symm I Z.symm Y.symm O.symm (by omega) U V
    omega
  by_cases D:0<(L h).win A
  · by_cases T:0<(L h).win B
    · exact G.fork J I K.symm O Y Z X U D T W
    exact G.fork K I.symm J.symm Y O Z.symm V W D (by omega) U
  exact G.loop I J K O Y Z X U V W (by omega) (by omega)

theorem Limits.disjoint (G:Limits N L) (I:i≠l) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (X:0<(L i).win A) (U:0<(L i).win B): (L l).win C=0:=by
  by_contra! R
  have W:0<(L l).win C:=by omega
  obtain ⟨h,J,K⟩:=Torus.Pencil.Trio.other I
  by_cases V:0<(L l).win A
  · exact G.three I K.symm J.symm O Y Z X U V W
  by_cases V₁:0<(L l).win B
  · exact G.three I K.symm J.symm O.symm Z Y U X V₁ W
  have D:=(G.scale l).solo O Y Z (by omega) (by omega)
  have E:=(G.scale h).total
  rw [Braid.row _ O Y Z] at E
  have :=(G.scale h).room C
  have :=G.last i l h A C B I K.symm J.symm Y O Z.symm
  have :=G.last i l h B C A I K.symm J.symm Z O.symm Y.symm
  omega

theorem Limits.rules (G:Limits N L):Quorum.Rules N L:=by
  refine ⟨G.scale,?_,G.last⟩
  intro i l h A B C I J K O Y Z X
  by_cases V:0<(L l).win B
  · by_cases W:0<(L h).seen C
    · have P:=G.disjoint I.symm Z O.symm Y.symm V
      have Q:=G.disjoint I Y O Z.symm X
      have D₁:(L l).win C=0:=by by_contra! D;have :=P (by omega);omega
      have D₂:(L i).win C=0:=by by_contra! D;have :=Q (by omega);omega
      have F₁:=(G.scale i).mass
      have F₂:=(G.scale l).mass
      rw [Braid.row _ O Y Z] at F₁ F₂
      have :=G.last i l h A B C I J K O Y Z W
      have :=G.last l i h A B C I.symm K J O Y Z W
      exact G.boundary i l h A B C I J K O Y Z X V (by omega)
    have :=(G.scale l).small B
    have :=(G.scale l).room B
    omega
  have :=(G.scale h).room C
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
