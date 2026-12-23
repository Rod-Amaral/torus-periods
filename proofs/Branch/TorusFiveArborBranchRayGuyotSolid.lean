import TorusFiveArborBranchRayGuyotExterior
namespace Torus.Pencil.Arbor.Depth.BranchRay.Guyot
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
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale

theorem heavy (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (Z:63≤matrix g 4 l U₀):675≤groupSize 3 6 f A:=by
  by_contra! L
  obtain ⟨r,R,Y,W⟩:=two_signs H T S Q Z L
  obtain ⟨V₀,C,X,J,K⟩:∃V₀ C:F,U₀≠V₀ ∧ U₀≠C ∧ V₀≠C:=
    ⟨U₀+1,U₀-1,(show ∀A:F,A≠A+1 ∧ A≠A-1 ∧ A+1≠A-1 by decide) U₀⟩
  have P:0<Matrix.rays (matrix f 5) i A r:=by omega
  have E (u:F) (D:0<matrix g 4 l u):10≤matrix g 4 l u:=by
    have :=Foray.cell_cost H T S R P Q D
    norm_num only [Nat.reduceAdd] at this
    omega
  have M:∃u v:F,u≠v ∧ Binary 5 g u v:=by
    have :=Ferry.total g 4 l X J K
    have :=E V₀
    have :=E C
    obtain ⟨e,B⟩:∃e:F,matrix g 4 l e=0:=by
      rcases (show matrix g 4 l V₀=0 ∨ matrix g 4 l C=0 by omega) with V|V
      · exact ⟨_,V⟩
      exact ⟨_,V⟩
    have F₁:=Foray.balance H T S R Q P W l e
    rw [B,mul_zero] at F₁
    refine ⟨e+1,e-1,(show ∀w:F,w+1≠w-1 by decide) e,fun x X₁=>?_⟩
    have U:g x≠e:=by
      intro N
      have V:0<groupSize 3 5 g e:=Wave.present_iff.mp ⟨x,X₁,N⟩
      norm_num only [Nat.reduceAdd] at F₁
      omega
    exact (show ∀u w:F,u≠w→u=w+1 ∨ u=w-1 by decide) _ _ U
  obtain ⟨u,v,N,D⟩:=M
  obtain ⟨o,B,I,U,Y₁⟩:=Guyot.outside (q:=27) H T S (by omega)
  have :=Gale.mass (a:=3) H T S I U Y₁ Q N D l U₀
  apply Passage.fresh H (prefix_tint T) Q l U₀
  exact Groups.enough (by change 3^4≤matrix g 4 l U₀;omega)

theorem solid (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (Z:Solid 3 3 ((g ∘ put l) ∘ put h) U₀):675≤groupSize 3 6 f A:=by
  have G:Cup 2 3 3 5 (localz z i l) (g ∘ put l):=
    ⟨(H.restrict i).restrict l,Q.down (H.restrict i).lip l,
      Passage.fee H (prefix_tint T) (prefix_tint Q) l⟩
  exact heavy H T S Q (l:=l) (U₀:=U₀) (Guyot.mass63 G Z)

end Torus.Pencil.Arbor.Depth.BranchRay.Guyot
