import TorusFiveArborFacetCost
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

structure Mini (D:Board):Prop where
  mass:∀i:F,∑u:F,D.win i u=9
  total:∀i:F,(∑u:F,D.seen i u)+D.tot i=18
  small:∀i u:F,D.win i u≤D.seen i u
  cap:∀i u:F,D.win i u≤7
  held:∀i u:F,D.hard i u≤D.win i u
  thin:∀i:F,D.tot i≤3
  bill:∀u i:F,(∑l:F,(D.win l u+D.seen l u+D.hard l u))+6*D.hard i u≤33
  all:∀u:F,∃i:F,0<D.win i u
  any:∃i u:F,0<D.hard i u
  first:∀i l h u v w:F,i≠l→i≠h→l≠h→u≠v→u≠w→v≠w→
    0<D.win i u→D.win l v+D.seen h w≤9
  cover:∀i l h u v w:F,i≠l→i≠h→l≠h→u≠v→u≠w→v≠w→
    0<D.hard i u→D.seen l v+D.seen h w≤9



theorem Mini.sum (G:Mini B₁) (i:F) (O:u≠v) (Y:u≠w) (Z:v≠w):
    B₁.win i u+B₁.win i v+B₁.win i w=9:=by
  have K:=G.mass i
  rwa [Braid.row _ O Y Z] at K

theorem Mini.light (G:Mini B₁) (i:F) (O:u≠v) (Y:u≠w) (Z:v≠w):
    B₁.seen i u+B₁.seen i v+B₁.seen i w+B₁.tot i=18:=by
  have K:=G.total i
  rwa [Braid.row _ O Y Z] at K


theorem Mini.charge (G:Mini B₁) (I:i≠l) (J:i≠h) (K:l≠h) (u:F):
    B₁.win i u+B₁.seen i u+B₁.hard i u+
      (B₁.win l u+B₁.seen l u+B₁.hard l u)+
      (B₁.win h u+B₁.seen h u+B₁.hard h u)+6*B₁.hard i u≤33:=by
  have E:=G.bill u i
  rwa [Braid.row _ I J K] at E

end Torus.Pencil.Arbor.Depth.Facet
