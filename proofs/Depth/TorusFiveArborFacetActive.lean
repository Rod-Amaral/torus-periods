import TorusFiveArborFacetMini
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

theorem Mini.active (G:Mini B₁) (i u:F):0<B₁.win i u:=by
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

theorem Mini.pair (G:Mini B₁) (I:i≠l) (O:u≠v):B₁.win i u+B₁.seen l v≤9:=by
  obtain ⟨h,X,Y⟩:=Trio.other I
  obtain ⟨w,W,T⟩:=Trio.other O
  exact G.first h i l w u v Y X I T W O (G.active h w)

theorem Mini.twice (G:Mini B₁) (I:i≠l) (u:F):
    2*B₁.seen i u≤9+B₁.win l u:=by
  obtain ⟨v,w,O,Y,Z⟩:=others u
  have :=G.sum l O Y Z
  have :=G.pair I.symm O.symm
  have :=G.pair I.symm Y.symm
  omega


theorem Mini.out (G:Mini B₁) (I:i≠l) (J:i≠h) (K:l≠h) (P:0<B₁.hard i u):
    18≤B₁.tot l+B₁.tot h+B₁.seen l u+B₁.seen h u:=by
  obtain ⟨v,w,O,Y,Z⟩:=others u
  have:=G.light l O Y Z
  have:=G.light h O Y Z
  have:=G.cover i l h u v w I J K O Y Z P
  have:=G.cover i l h u w v I J K Y O Z.symm P
  omega


theorem Mini.light_cell (G:Mini B₁) (i u:F):B₁.hard i u≤2:=by
  by_contra! R
  obtain ⟨l,h,I,J,K⟩:=Rift.others i
  have:=G.out I J K (show 0<B₁.hard i u by omega)
  have:=G.thin l
  have:=G.thin h
  have:=G.small i u
  have:=G.held i u
  have:=G.charge I J K u
  omega

theorem Mini.light_win (G:Mini B₁) (i u:F):B₁.win i u≤6:=by
  obtain ⟨l,h,I,J,K⟩:=Rift.others i
  have:=G.twice I u
  have:=G.twice J u
  have:=G.small i u
  have:=G.small l u
  have:=G.small h u
  have:=G.charge I J K u
  omega

end Torus.Pencil.Arbor.Depth.Facet
