import TorusFiveArborBranchRayGlassMixed
namespace Torus.Pencil.Arbor.Depth.BranchRay.Glass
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

theorem next15 (G:Cup 2 4 2 7 z f)
    (S:Solid 3 3 (f ∘ put i) A) (I:i≠l):15≤matrix f 3 l A:=
  fifteen (G.good.restrict l) (G.tint.down G.good.lip l) (fun _ U=>Glass.limit G S I U)

theorem large (G:Cup 3 3 3 7 z f)
    (S:Solid 3 3 ((f ∘ put o) ∘ put i) A)
    (E:69≤matrix f 4 o A):153≤groupSize 3 5 f A:=by
  obtain ⟨u,v,I,J,K⟩:∃u v:F,o≠u ∧ o≠v ∧ u≠v:=
    ⟨o+1,o-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) o⟩
  have U (r:F) (R:r≠0):Matrix.rays (matrix f 4) o A r≤39:=by
    have X:=far G (by decide) S R
    rw [Matrix.rays] at X ⊢
    have D (u B:F):matrix f 4 u B=3*matrix f 3 u B:=
      Refract.scale (k:=1) (t:=2) (G.good.restrict u).lip (G.tint.down G.good.lip u) B
    norm_num only [Nat.reducePow,Nat.reduceAdd] at X
    have :=D (o+1) (A+r)
    have :=D (o-1) (A-r)
    omega
  have Z:=charges f A 4 I J K
  have :=U 1 one_ne_zero
  have :=U (-1) (by decide)
  rw [sum_total _ _ _ I J K]
  omega

theorem over153 (G:Cup 3 3 3 7 z f)
    (S:Solid 3 3 ((f ∘ put o) ∘ put i) A):153≤groupSize 3 5 f A:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have D:matrix (f ∘ put o) 3 i A=27:=full_size S
  have V:matrix f 4 o A=matrix (f ∘ put o) 3 i A+
      (matrix (f ∘ put o) 3 l A+matrix (f ∘ put o) 3 h A):=
    sum_total _ _ _ I J K
  have Q:=G.down o
  have L:=next15 Q S I
  have Y:=next15 Q S J
  by_cases Z:69≤matrix f 4 o A
  · exact large G S Z
  have N:¬Solid 3 3 ((f ∘ put o) ∘ put l) A:=fun H=>by
    have :matrix (f ∘ put o) 3 l A=27:=full_size H
    omega
  unfold Solid at N
  push Not at N
  obtain ⟨x,X,M⟩:=N
  let B:=f (put o (put l x))
  have U:A≠B:=Ne.symm M
  obtain ⟨C,F₁,F₂⟩:=Torus.Pencil.Trio.other U
  have P:0<matrix (f ∘ put o) 3 l B:=Wave.present_iff.mp ⟨x,X,rfl⟩
  have E:=Q.single (by decide) S I U F₂.symm F₁.symm P J K
  have T:=total (f ∘ put o) 3 h U F₂.symm F₁.symm
  have R:0<matrix (f ∘ put o) 3 h B:=by
    norm_num only [Nat.reduceAdd] at E
    omega
  exact pair_major G ⟨Q,I,J,K,U,F₂.symm,F₁.symm,S,P,R⟩

theorem high729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f):
    ∃i A:F,153≤matrix f 5 i A:=by
  obtain ⟨i,Q⟩:=slice_down (Forest.solid27 H T)
  obtain ⟨o,Q⟩:=slice_down Q
  obtain ⟨l,x,_,Q⟩:=slice_down Q
  let A:=f (put i (put o (put l x)))
  have S:Solid 3 3 (((f ∘ put i) ∘ put o) ∘ put l) A:=fun y Y=>Q y Y (by simp)
  exact ⟨i,A,over153 ((Forge.top H T).down i) S⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Glass
