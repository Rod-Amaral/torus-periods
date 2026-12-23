import TorusFiveArborBranchRayFerrySingle
namespace Torus.Pencil.Arbor.Depth.BranchRay.Ferry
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
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal

def Spot (f:ℕ→F) (i A:F):Prop:=∃o:F,Solid 3 2 ((f ∘ put i) ∘ put o) A

/-- Six or more points spread across two or more groups of nine. -/
def Broad (f:ℕ→F) (i A:F):Prop:=6≤matrix f 3 i A ∧ (matrix f 3 i A≤9 → ∀o:F,matrix (f ∘ put i) 2 o A<matrix f 3 i A)

theorem Spot.nine (S:Spot f i A):9≤matrix f 3 i A:=by
  obtain ⟨o,S⟩:=S
  unfold matrix
  rw [row_sum (i:=o) 2 (f ∘ put i) A zero_ne_one,full_size S]
  exact Nat.le_add_right _ _

theorem Stage.rigid (G:Stage z f) (R:(q:F)=r) (R₁:r≠0)
    (D:∀y<3^3,f (put l y)=B→Chord.Near 2 2 q z (put i x) (put l y))
    (M:6≤matrix f 3 l B) (U:21≤Matrix.rays (matrix f 3) l B r):
    ∃o:F,matrix f 3 l B=matrix (f ∘ put l) 2 o B:=by
  have P:0<matrix f 3 l B:=by omega
  unfold matrix groupSize at P
  obtain ⟨u,Y⟩:=card_pos.mp P
  obtain ⟨Y,C⟩:=mem_filter.mp Y
  obtain ⟨o,v,V,rfl⟩:=breakdown (mem_range.mp Y)
  have L:=Peak.limit G.good G.tint R₁ (i:=l) (A:=B) (put_lt o V) C
  have Z (h:F) (N:o≠h):matrix (f ∘ put l) 2 h B=0:=by
    have X:=G.unit R D N V C
    have W:=Refract.scale (k:=1) (t:=0) ((G.good.restrict l).restrict h).lip
      ((G.tint.down G.good.lip l).down (G.good.restrict l).lip h) B
    norm_num only [Nat.reducePow,Nat.reduceAdd] at X W L
    unfold matrix at *
    omega
  have Z₁:=Z (o+1) (by simp)
  have Z₂:=Z (o-1) ((show ∀u:F,u≠u-1 by decide) o)
  refine ⟨o,?_⟩
  unfold matrix at *
  rw [row_sum (i:=o) 2 (f ∘ put l) B zero_ne_one,Z₁,Z₂,add_zero,add_zero]

theorem Stage.double (G:Stage z f) (X:x<3^3) (D:f (put i x)=A) (I:i≠l) (J:i≠h) (K:l≠h)
    (R:r≠0) (E:B-A=r*(l-i)) (F₁:C-A=r*(h-i)) (V:Broad f l B)
    (M:matrix f 3 l B≤9 → 21≤matrix f 3 i A+matrix f 3 h C):
    2≤#(scope z f (put i x) l B r):=by
  by_contra! L
  obtain ⟨q,Q,P⟩:=G.fixed X D I E (lt_of_lt_of_le (by decide) V.1) (by omega)
  have Y:=G.ceiling X I (Q.symm ▸ R) P
  suffices U:21≤Matrix.rays (matrix f 3) l B r by
    obtain ⟨o,O⟩:=G.rigid Q R P V.1 U
    exact (V.2 Y o).ne O.symm
  rw [rays_ext _ I.symm K J,show B+r*(i-l)=A by linear_combination E,
    show B+r*(h-l)=C by linear_combination E-F₁]
  exact M Y

theorem Stage.prohibit (G:Stage z f) (W:Orchard.Mixed 3 f)
    (I:i≠l) (J:i≠h) (K:l≠h) (U:A≠B) (V:A≠C) (Y:B≠C)
    (S:Spot f i A) (P:Broad f l B) (Q:Broad f h C)
    (M:15≤matrix f 3 i A ∨ 12≤matrix f 3 l B ∨ 12≤matrix f 3 h C):False:=by
  obtain ⟨r,R,E,F₁⟩:=Lens.different3 i l h A B C I.symm J.symm K U V.symm Y.symm
  have Z:=S.nine
  obtain ⟨o,S⟩:=S
  have X:put o 0<3^3:=put_lt o (by decide:0<3^2)
  have D:f (put i (put o 0))=A:=S _ (by decide)
  have L₁:=G.double X D I J K R E F₁ P (by have :=Q.1;omega)
  have L₂:=G.double X D J I K.symm R F₁ E Q (by have :=P.1;omega)
  have T:=G.split W S I J K R B C
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Ferry
