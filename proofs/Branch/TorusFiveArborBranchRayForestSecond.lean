import TorusFiveArborBranchRayForestSix
namespace Torus.Pencil.Arbor.Depth.BranchRay.Forest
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

theorem common_busy (M:F→F→ℕ) (U:A≠B) (V:A≠C) (Y:B≠C)
    (Q:∀l:F,i≠l→0<M l A):busy M i B:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have :=Q l I
  have :=Q h J
  exact sides _ I J K U.symm Y V (by omega) (by omega)

theorem second27 (H:Feasible 3 3 11 z) (T:Tint 3 3 1 z f)
    (X:groupSize 3 3 f B=18) (M:∀o:F,matrix f 2 o B=6)
    (L:∀o:F,busy (matrix f 2) o B) (R:r≠0) (Y:Ray 3 2 z f B r)
    (U:Roomy 3 2 8 z f B) (K:Roomy 3 3 5 z f B):
    PartialPrefix 3 3 4 z f B ∧ ∃x<3^3,f x=B ∧ 48≤need 3 3 4 z x:=by
  have P (o:F) (d:ℕ) (D:0<d) (V:d<4):Roomy 2 d 2 (child z o) (f ∘ put o) B:=by
    rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl
    · intro t N x X C
      have E:=Peak.limit H T N (i:=o) (A:=B) X C
      have F₁:=Peak.positive (M:=matrix f 2) (i:=o) (A:=B) (L o) N
      norm_num only [Nat.reducePow,Nat.reduceAdd] at E
      omega
    · exact U.down H.lip (by decide) o
    exact K.down H.lip (by decide) o
  have D (o:F):=second9 (H.restrict o) (T.down H.lip o) (M o) (P o)
  have V:PartialPrefix 3 3 3 z f B:=by
    apply (Y.screen (agree_digit T B)).uniform R H (agree_digit T B)
    · intro o;rw [M];decide
    intro o
    exact stripe_whole H.lip (lower_prefix (D o).1 (by decide:2≤4)) (by rw [M];decide)
  obtain ⟨Z,x,X₁,E,F₁⟩:=D 0
  have J:PartialPrefix 3 3 4 z f B:=by
    apply Peak.gather H.lip V (lower_prefix Z (by decide:3≤4))
    · exact lt_of_lt_of_eq (by decide) (M 0).symm
    change ∀r:F,r≠0 → ∀x<3^3,f x=B → load 3 3 r z x<matrix f 2 0 B
    rw [M]
    exact fun r R x X C=>lt_of_le_of_lt (K r R x X C) (by decide)
  have A₁:=Groups.price_step H.lip J (i:=0) X₁ E 3
  have M₁:groupSize 3 2 (f ∘ put 0) B=6:=M 0
  rw [X,M₁] at A₁
  norm_num only [Nat.reduceAdd] at A₁
  exact ⟨J,put 0 x,put_lt 0 X₁,E,by omega⟩

theorem uniform6 (G:Ferry.Stage z f) (W:Orchard.Mixed 3 f)
    (X:matrix f 3 l B=18) (o:F):matrix (f ∘ put l) 2 o B=6:=by
  have E (h:F):matrix (f ∘ put l) 2 h B≤6:=by
    by_contra! R
    exact G.no18 W (G.seven R) X.ge
  obtain ⟨u,v,I,J,K⟩:∃u v:F,o≠u ∧ o≠v ∧ u≠v:=
    ⟨o+1,o-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) o⟩
  have T:matrix f 3 l B=matrix (f ∘ put l) 2 o B+
      (matrix (f ∘ put l) 2 u B+matrix (f ∘ put l) 2 v B):=sum_total _ _ _ I J K
  have :=E o
  have :=E u
  have :=E v
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Forest
