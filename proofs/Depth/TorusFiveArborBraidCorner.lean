import TorusFiveArborBraidFork
namespace Torus.Pencil.Arbor.Depth.Braid
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave Torus.Pencil.Arbor.Depth.Trail
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Duet
variable {N H₀:ℕ} {a₁ a₂ j₀:ZMod 3} {δ:F→F}
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

structure Corner (M:Map') (δ:F→F) (N:ℕ) (i u v w:F):Prop where
  miss:δ i=w
  other:∀l:F,l≠i→δ l=v
  dist:u≠v ∧ u≠w ∧ v≠w
  majority:N<2*M i u
  side:∀r:F,r≠0 → beam M i u r=M (i+1) w
  full:∀r:F,r≠0 → beam M i v r=N
  enough:N≤M (i+1) w+M i u

theorem rotating (Q:u≠v) (V:u≠w) (U:v≠w) (R:r≠0):
    (u+r=v ∧ u-r=w) ∨ (u+r=w ∧ u-r=v):=by
  revert u v w r
  decide +kernel

theorem Frame.corner (G:Frame M δ N) (I:δ (i+1)=δ (i-1)) (J:δ i≠δ (i+1)):
    ∃u v w:F,Corner M δ N i u v w:=by
  let w:=δ i
  let v:=δ (i+1)
  have Z:δ (i-1)=v:=I.symm
  have K:v≠w:=J.symm
  obtain ⟨u,U,T⟩:=Trio.other K
  have V:u≠v:=by assumption
  have W:u≠w:=by assumption
  obtain ⟨L,P,Q⟩:=signs i
  have X₁:=G.pair (i:=i) V W K
  have X₂:=G.pair (i:=i+1) W V K.symm
  have X₃:=G.pair (i:=i-1) W (by rw [Z];exact V) (by rw [Z];exact K.symm)
  obtain ⟨A₁,A₂,A₃⟩:=G.three L P Q V.symm K W K V (by rw [Z];exact K.symm)
  obtain ⟨B₁,B₂,B₃⟩:=G.three L P Q K V.symm W.symm K K.symm (by rw [Z];exact V)
  have O:=G.odd
  have R₁:M (i+1) v=0:=G.zero _
  have R₂:M (i-1) v=0:=by rw [←Z];exact G.zero _
  refine ⟨u,v,w,rfl,?_,⟨V,W,K⟩,by omega,?_,?_,by omega⟩
  · intro l N
    have D:∀i l:F,l≠i→l=i+1 ∨ l=i-1:=by decide
    rcases D _ _ N with rfl|rfl
    · rfl
    exact Z
  · intro r R
    unfold beam
    rcases rotating V W K R with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> omega
  intro r R
  unfold beam
  rcases rotating V.symm K W R with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> omega

end Torus.Pencil.Arbor.Depth.Braid
