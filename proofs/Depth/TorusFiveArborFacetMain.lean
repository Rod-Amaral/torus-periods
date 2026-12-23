import TorusFiveArborFacetBoard
namespace Torus.Pencil.Arbor.Depth.Facet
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
open Torus.Pencil.Arbor.Depth.Chord Torus.Pencil.Arbor.Depth.Bloom Torus.Pencil.Arbor.Depth.Rift
variable {a₀:ℕ}
open Torus.Pencil.Arbor.Depth.Refract Torus.Chain.Canopy.Jump Torus.Chain.Divide Torus.RowGraph
variable {B₁:Rift.Board}

theorem exclude3 (J:4≤d) (H:Feasible 3 6 (6+(3+d+1)) z) (T:Tint 3 6 3 z f)
    (G:∀u:F,Gain 6 d z f u):False:=by
  have E (i:F):∃D:Quorum.Poll,Stats 2 (f ∘ put i) D:=
    stats (k:=2) (H.restrict i) (T.down H.lip i)
      (fun u=>lower_gain ((G u).down i) (by omega))
  choose L P using E
  have A (u:F):Charge 1 3 3 d f u z 2187:=
    ⟨H,T,G u,fun _ X _=>Reserve.upper (b:=3) (D:=d) H rfl X⟩
  exact (mini3 A J P).expand.absurd

theorem no3 (H:Feasible 3 6 14 z) (T:Tint 3 6 3 z f)
    (G:∀u:F,Gain 6 4 z f u):False:=exclude3 (d:=4) (by decide) H T G


theorem every3 (H:Feasible 3 (a+6) (2*(a+6)+2) z)
    (P:Prefix 3 (a+6) (a+3) z) (W:t<3^a):
    ∃x:ℕ,x<3^(a+6) ∧ ∃y:ℕ,y<3^(a+6) ∧ ∃j:ℕ,a≤j ∧ 0<j ∧ j<a+6 ∧
      (3:ℤ)^a∣(x:ℤ)-t ∧ (3:ℤ)^j∣(y:ℤ)-x ∧ (3:ℤ)^(a+4)∣z y-z x ∧
      ¬(3:ℤ)^(a+4+j)∣z y-z x:=by
  obtain ⟨f,T⟩:=P.tint
  rw [show 2*(a+6)+2=a+6+(3+(a+4)+1) by omega] at H
  obtain ⟨x,X,y,Y,j,A,J,B,E,U,K⟩:=block_pair (b:=3) (s:=3) (d:=a+4)
    (fun h t g=>exclude3 (by omega) h t g) H T W
  have C: (3:ℤ)^(a+4)∣z y-z x:=(T.diff X Y).mp U
  refine ⟨x,X,y,Y,j,A,?_,J,B,E,C,K⟩
  apply Nat.pos_of_ne_zero
  rintro rfl
  exact K C


theorem witness3 (H:Feasible 3 6 14 z) (P:Prefix 3 6 3 z):
    ∃x:ℕ,x<729 ∧ ∃y:ℕ,y<729 ∧ ∃j:ℕ,0<j ∧ j≤5 ∧ (3:ℤ)^j∣(y:ℤ)-x ∧
      (3:ℤ)^4∣z y-z x ∧ ¬(3:ℤ)^(4+j)∣z y-z x:=by
  obtain ⟨x,X,y,Y,j,_,L,J,_,A,B,C⟩:=every3 (a:=0) (t:=0) H P (by decide)
  exact ⟨x,X,y,Y,j,L,by omega,A,B,C⟩


end Torus.Pencil.Arbor.Depth.Facet
