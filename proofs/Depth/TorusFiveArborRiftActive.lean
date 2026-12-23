import TorusFiveArborRiftBasic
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

theorem Grid.active (G:Grid B₁) (i u:F):0<B₁.win i u:=by
  by_contra! R
  obtain ⟨l,L⟩:=G.all u
  have I:i≠l:=by rintro rfl;omega
  obtain ⟨h,Y₁,Z₁⟩:=Trio.other I
  have J:i≠h:=Z₁.symm
  have K:l≠h:=Y₁.symm
  obtain ⟨v,w,O,Y,Z⟩:=others u
  have A:=G.sum i O Y Z
  have B:=G.sum l O Y Z
  have C:=G.light h O Y Z
  have D:=G.thin h
  have :=G.cap i v
  have :=G.cap i w
  have :=G.cap l u
  have V:0<B₁.win i v:=by omega
  have W:0<B₁.win i w:=by omega
  have a₁:=G.first l i h u v w I.symm K J O Y Z L
  have a₂:=G.first l i h u w v I.symm K J Y O Z.symm L
  have b₁:=G.first i l h v w u I J K Z O.symm Y.symm V
  have b₂:=G.first i l h w v u I J K Z.symm Y.symm O.symm W
  have c₁:=G.first i l h v u w I J K O.symm Z Y V
  have c₂:=G.first i l h w u v I J K Y.symm Z.symm O W
  have d₁:=G.first l i h v w u I.symm K J Z O.symm Y.symm
  have d₂:=G.first l i h w v u I.symm K J Z.symm Y.symm O.symm
  by_cases P:0<B₁.win l v
  · have:=d₁ P
    by_cases Q:0<B₁.win l w
    · have:=d₂ Q
      omega
    omega
  have:=d₂ (by omega)
  omega

theorem Grid.pair (G:Grid B₁) (I:i≠l) (O:u≠v):B₁.win i u+B₁.seen l v≤81:=by
  obtain ⟨h,X,Y⟩:=Trio.other I
  obtain ⟨w,W,T⟩:=Trio.other O
  exact G.first h i l w u v Y X I T W O (G.active h w)

theorem Grid.twice (G:Grid B₁) (I:i≠l) (u:F):
    2*B₁.seen i u≤81+B₁.win l u:=by
  obtain ⟨v,w,O,Y,Z⟩:=others u
  have :=G.sum l O Y Z
  have :=G.pair I.symm O.symm
  have :=G.pair I.symm Y.symm
  omega

end Torus.Pencil.Arbor.Depth.Rift
