import TorusFiveArborBranchRayHorizonImage
namespace Torus.Pencil.Arbor.Depth.BranchRay.Horizon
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
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor
open Torus.Pencil.Arbor.Depth.BranchRay.Haven
open Torus.Pencil.Arbor.Depth.BranchRay.Peak

theorem cramped (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (Q:PartialPrefix 3 5 5 (child z i) (f ∘ put i) A)
    (S:Solid 3 4 ((f ∘ put i) ∘ put o) A)
    (L:711≤groupSize 3 6 f A) (J:234≤matrix f 5 i A)
    (I:i≠l) (M:¬Solid 3 5 (f ∘ put i) A) (N:¬Solid 3 5 (f ∘ put l) A):False:=by
  unfold Solid at M N
  push Not at M N
  obtain ⟨y,Y,U⟩:=N
  obtain ⟨x,X,V⟩:=M
  obtain ⟨h,u,D,rfl⟩:=breakdown X
  have K:o≠h:=by
    intro G
    subst h
    exact V (S _ D)
  have G:=H.restrict i
  have Z:=G.restrict o
  have P:Prefix 3 4 4 (localz z i o):=
    fun x X y Y=>Harbor.down G.lip Q o _ X (S _ X) _ Y (S _ Y)
  have E:0<matrix f 5 l (f (put l y)):=Wave.present_iff.mp ⟨y,Y,rfl⟩
  obtain ⟨q,R,Q₀,W⟩:=sight H T S P I (Ne.symm U) E (by decide)
  apply clash Z P Q₀ R W _ (fun _ X=>bank H T Q S L J X)
  intro j
  have V₀:0<matrix (f ∘ put i) 4 h (f (put i (put h u))):=Wave.present_iff.mp ⟨u,D,rfl⟩
  have S₀:Solid 3 3 (((f ∘ put i) ∘ put o) ∘ put j) A:=fun _ X=>S _ (put_lt j X)
  exact sight G (T.down H.lip i) S₀ (P.down Z.lip j) K (Ne.symm V) V₀ (by decide)

/-- Every solid fifth-trit class of size 243 has outside points with
    matching fifth trit and at least two different sixth trits. -/
theorem varies (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A):Passage.Vary z f i A:=by
  by_contra N
  have E (l:F) (I:i≠l):¬Solid 3 5 (f ∘ put l) A:=fun W=>N (Passage.varies H T I.symm W)
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  obtain ⟨B,C,P⟩:=Haven.peer H T S N I
  obtain ⟨D,o,W⟩:=Haven.reduced P
  have Y:o≠o+1:=by simp
  exact cramped H T P.lock (W _ Y) (Haven.mass711 H T S N) D K (E l I) (E h J)

theorem site (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g) (l:F):
    Layer 3 3 6 (localz z i l) (g ∘ put l):=
  Passage.site H T S Q (Horizon.varies H T S) l
end Torus.Pencil.Arbor.Depth.BranchRay.Horizon
