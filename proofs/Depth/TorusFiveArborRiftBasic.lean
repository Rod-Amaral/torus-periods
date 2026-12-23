import TorusFiveArborQuotaLimit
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

structure Board where
  win:F→F→ℕ
  seen:F→F→ℕ
  hard:F→F→ℕ

def Board.tot (D:Board) (i:F):ℕ:=∑u:F,D.hard i u
def Board.weight (D:Board) (i u:F):ℕ:=D.win i u+D.seen i u+3*D.hard i u

structure Grid (D:Board):Prop where
  mass:∀i:F,∑u:F,D.win i u=81
  total:∀i:F,(∑u:F,D.seen i u)+D.tot i=162
  small:∀i u:F,D.win i u≤D.seen i u
  cap:∀i u:F,D.win i u≤59
  cell:∀i u:F,D.hard i u≤21
  thin:∀i:F,D.tot i≤30
  column:∀u:F,∑i:F,D.weight i u≤303
  all:∀u:F,∃i:F,0<D.win i u
  any:∃i u:F,0<D.hard i u
  first:∀i l h u v w:F,i≠l→i≠h→l≠h→u≠v→u≠w→v≠w→
    0<D.win i u→D.win l v+D.seen h w≤81
  cover:∀i l h u v w:F,i≠l→i≠h→l≠h→u≠v→u≠w→v≠w→
    0<D.hard i u→D.seen l v+D.seen h w≤81

theorem others (i:F):∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
  ⟨i+1,i-1,Braid.signs i⟩

variable {B₁:Board}

theorem Grid.sum (G:Grid B₁) (i:F) (O:u≠v) (Y:u≠w) (Z:v≠w):
    B₁.win i u+B₁.win i v+B₁.win i w=81:=by
  have K:=G.mass i
  rwa [Braid.row _ O Y Z] at K

theorem Grid.light (G:Grid B₁) (i:F) (O:u≠v) (Y:u≠w) (Z:v≠w):
    B₁.seen i u+B₁.seen i v+B₁.seen i w+B₁.tot i=162:=by
  have K:=G.total i
  rwa [Braid.row _ O Y Z] at K

theorem Grid.paid (G:Grid B₁) (I:i≠l) (J:i≠h) (K:l≠h) (u:F):
    B₁.weight i u+B₁.weight l u+B₁.weight h u≤303:=by
  have T:=G.column u
  rwa [Braid.row _ I J K] at T

end Torus.Pencil.Arbor.Depth.Rift
