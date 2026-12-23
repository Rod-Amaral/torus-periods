import TorusFiveArborBranchRayForty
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

theorem island_bound (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B) (S:Spread f A)
    (i l:F) (Z:Gain 4 6 (child (child z i) l) (g ∘ put l) A)
    (U:∀x<3^4,g (put l x)=A→f (put i (put l x))=A):
    groupSize 3 4 (g ∘ put l) A≤40:=by
  by_cases P:0<groupSize 3 4 (g ∘ put l) A
  · have K:=envelope (t:=4) (m:=4) (b:=1) H rfl (by decide)
      T V N Z P U (fun j _=>S.locate V N j)
    exact forty (S.row_bounds _).1 (S.row_bounds _).1 (S.other_bound i l) K.1 K.2
  omega

theorem cell_bound (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B) (S:Spread f A)
    (i l:F) (Z:Gain 4 6 (child (child z i) l) ((f ∘ put i) ∘ put l) A):
    weight 4 f A i l≤40:=
  island_bound H T V N S i l Z (fun _ _ C=>C)

theorem Spread.flip (S:Spread f A) (V:Binary 6 f A B) (N:A≠B):Spread f B:=by
  intro i l
  have K:=((V.down i).down l).total N
  have P:=S i l
  unfold weight at *
  norm_num at K P ⊢
  omega

theorem no_double (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B) (S:Spread f A)
    (i l:F) (Z:Gain 4 6 (child (child z i) l) ((f ∘ put i) ∘ put l) A)
    (Z':Gain 4 6 (child (child z i) l) ((f ∘ put i) ∘ put l) B):False:=by
  have K:=((V.down i).down l).total N
  have P:=cell_bound H T V N S i l Z
  have Q:=cell_bound H T V.swap N.symm (S.flip V N) i l Z'
  unfold weight at *
  norm_num at K P Q
  omega
end Torus.Pencil.Arbor.Depth.BranchRay
