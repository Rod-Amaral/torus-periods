import TorusFiveArborRiftColumn
namespace Torus.Pencil.Arbor.Depth.Rift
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
open Torus.Pencil.Arbor.Depth.Bloom Torus.Pencil.Arbor.Depth.Quota
variable {B₁:Board}

theorem Grid.other (G:Grid B₁) (H:21<B₁.tot i) (u:F):∃v:F,u≠v ∧ 0<B₁.hard i v:=by
  obtain ⟨v,w,O,Y,Z⟩:=others u
  by_contra! R
  have:=R v O
  have:=R w Y
  have:=G.cell i u
  unfold Board.tot at H
  rw [Braid.row _ O Y Z] at H
  omega

theorem Grid.impossible (G:Grid B₁) (I:i≠l) (A:21<B₁.tot i) (B:21<B₁.tot l):False:=by
  obtain ⟨h,X,T⟩:=Trio.other I
  have J:i≠h:=T.symm
  have K:l≠h:=X.symm
  obtain ⟨u,U⟩:=G.some h
  obtain ⟨v,O,V⟩:=G.other A u
  obtain ⟨w,Y,W⟩:=G.other B u
  have F₁:v=w:=by
    by_contra R
    exact G.matching T X I O Y R U V W
  subst w
  obtain ⟨w,E,C⟩:=Trio.other O
  have D₁:B₁.hard i w=0:=Nat.eq_zero_of_not_pos
    (fun P=>G.matching T X I C.symm O E U P W)
  have D₂:B₁.hard l w=0:=Nat.eq_zero_of_not_pos
    (fun P=>G.matching T X I O C.symm E.symm U V P)
  unfold Board.tot at A B
  rw [Braid.row _ O C.symm E.symm] at A B
  have:=G.cell i v
  have:=G.cell l v
  have P:0<B₁.hard i u:=by omega
  have Q:0<B₁.hard l u:=by omega
  have D₃:B₁.hard h w=0:=Nat.eq_zero_of_not_pos
    (fun R=>G.matching I J K O C.symm E.symm P W R)
  exact G.fork I J K O C.symm E.symm P Q U D₁ D₂ D₃

theorem Grid.absurd (G:Grid B₁):False:=by
  obtain ⟨l,h,I,J,K⟩:=others 0
  by_cases Z:21<B₁.tot 0
  · by_cases T:21<B₁.tot l
    · exact G.impossible I Z T
    exact G.impossible J Z (lt_of_not_ge (G.two_rows K (by omega)))
  have L:B₁.tot 0≤21:=by omega
  exact G.impossible K (lt_of_not_ge (G.two_rows I L)) (lt_of_not_ge (G.two_rows J L))

end Torus.Pencil.Arbor.Depth.Rift
