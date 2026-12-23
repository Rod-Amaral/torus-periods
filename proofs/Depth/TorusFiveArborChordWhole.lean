import TorusFiveArborChordBoth
namespace Torus.Pencil.Arbor.Depth.Chord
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
open Torus.Pencil.Arbor.Depth.Quorum
variable {L:F→Quorum.Poll} {D:Quorum.Poll} {c g₁ g₂:ℕ} {U V:Finset ℕ} {o₁ o₂:ℕ}

theorem model (H:Feasible 3 (a+1) n z) (T:Tint 3 (a+1) a z f)
    (G:∀u:F,Gain (a+1) (a+1) z f u) (S:¬ConstantClass (a+1) a f):
    ∃D:Quorum.Poll,Quorum.Model a f D:=by
  induction a generalizing n z f with
  | zero=>exact Quorum.start H T S
  | succ a ih=>
    have H₁:=H.raise_height (Nat.le_succ n)
    have E (i:F):∃D:Quorum.Poll,Quorum.Model a (f ∘ put i) D:=
      ih (H₁.restrict i) (T.down H.lip i)
        (fun u=>lower_gain ((G u).down i) (by omega)) (fun Q=>S Q.up)
    choose L P using E
    exact ⟨_,Quorum.Model.join P (rules H T G P)⟩

theorem large (H:Feasible 3 (a+1) n z) (T:Tint 3 (a+1) a z f)
    (G:∀u:F,Gain (a+1) (a+1) z f u) (S:¬ConstantClass (a+1) a f):
    ∃u:F,4*3^a≤3*groupSize 3 (a+1) f u:=by
  obtain ⟨D,P⟩:=model H T G S
  obtain ⟨u,Q⟩:=P.scale.large
  exact ⟨u,by rw [P.count];exact Q⟩

theorem frozen729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (G:∀u:F,Gain 6 6 z f u):
    ∃x:ℕ,x<729 ∧ ∀y:ℕ,y<729→(3:ℤ)^5∣(y:ℤ)-x→(3:ℤ)^6∣z y-z x:=by
  have K:ConstantClass 6 5 f:=by
    by_contra S
    obtain ⟨u,Q⟩:=large H T G S
    have :=Canopy.bound729 H (G u)
    norm_num only at Q
    omega
  obtain ⟨x,X,P⟩:=K
  exact ⟨x,X,fun y Y J=>(T.diff X Y).mp (P y Y J).symm⟩

end Torus.Pencil.Arbor.Depth.Chord
