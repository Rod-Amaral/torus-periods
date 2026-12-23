import TorusFiveArborRiftRow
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

theorem Grid.matching (G:Grid B₁) (I:i≠l) (J:i≠h) (K:l≠h)
    (O:u≠v) (Y:u≠w) (Z:v≠w)
    (P:0<B₁.hard i u) (Q:0<B₁.hard l v) (R:0<B₁.hard h w):False:=by
  have:=G.out I J K P
  have:=G.out I.symm K J Q
  have:=G.out J.symm K.symm I R
  have:=G.cover i l h u w v I J K Y O Z.symm P
  have:=G.cover l i h v w u I.symm K J Z O.symm Y.symm Q
  have:=G.cover h i l w v u J.symm K.symm I Z.symm Y.symm O.symm R
  have:=G.thin i
  have:=G.thin l
  have:=G.thin h
  omega

theorem Grid.full (G:Grid B₁) (I:i≠l) (J:i≠h) (K:l≠h)
    (P:0<B₁.hard i u) (Q:0<B₁.hard l u) (R:0<B₁.hard h u):
    61+B₁.hard i u+B₁.hard l u+B₁.hard h u≤B₁.tot i+B₁.tot l+B₁.tot h:=by
  have:=G.out I J K P
  have:=G.out I.symm K J Q
  have:=G.out J.symm K.symm I R
  have:=G.twice I u
  have:=G.twice K u
  have:=G.twice J.symm u
  have T:=G.paid I J K u
  unfold Board.weight at T
  omega

theorem Grid.fork (G:Grid B₁) (I:i≠l) (J:i≠h) (K:l≠h)
    (O:u≠v) (Y:u≠w) (Z:v≠w)
    (P:0<B₁.hard i u) (Q:0<B₁.hard l u) (R:0<B₁.hard h u)
    (A:B₁.hard i w=0) (B:B₁.hard l w=0) (C:B₁.hard h w=0):False:=by
  have E:=G.full I J K P Q R
  have D (j:F):B₁.tot j=B₁.hard j u+B₁.hard j v+B₁.hard j w:=
    Braid.row _ O Y Z
  have:=D i
  have:=D l
  have:=D h
  have:=G.cell i v
  have:=G.cell l v
  have:=G.cell h v
  have:=G.thin i
  have:=G.thin l
  have:=G.thin h
  have:=G.full (u:=v) I J K (by omega) (by omega) (by omega)
  omega

end Torus.Pencil.Arbor.Depth.Rift
