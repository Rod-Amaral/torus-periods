import TorusFiveArborRiftActive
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

theorem Grid.out (G:Grid B₁) (I:i≠l) (J:i≠h) (K:l≠h) (P:0<B₁.hard i u):
    162≤B₁.tot l+B₁.tot h+B₁.seen l u+B₁.seen h u:=by
  obtain ⟨v,w,O,Y,Z⟩:=others u
  have:=G.light l O Y Z
  have:=G.light h O Y Z
  have:=G.cover i l h u v w I J K O Y Z P
  have:=G.cover i l h u w v I J K Y O Z.symm P
  omega

theorem Grid.lower (G:Grid B₁) (I:i≠l) (J:i≠h) (K:l≠h) (P:0<B₁.hard i u):
    264+3*(B₁.hard i u+B₁.hard l u+B₁.hard h u)≤6*(B₁.tot l+B₁.tot h)+B₁.tot i:=by
  obtain ⟨v,w,O,Y,Z⟩:=others u
  have:=G.out I J K P
  have:=G.twice I.symm u
  have:=G.twice J.symm u
  have:=G.twice K u
  have:=G.twice K.symm u
  have:=G.pair I.symm O
  have:=G.pair J.symm Y
  have:=G.light i O Y Z
  have V:=G.paid I J K u
  unfold Board.weight at V
  omega

theorem Grid.some (G:Grid B₁) (i:F):∃u:F,0<B₁.hard i u:=by
  by_contra! R
  have E:B₁.tot i=0:=sum_eq_zero (s:=univ) (fun u _=>Nat.eq_zero_of_le_zero (R u))
  obtain ⟨l,u,U⟩:=G.any
  have I:l≠i:=by rintro rfl;have:=R u;omega
  obtain ⟨h,X,Y⟩:=Trio.other I
  have:=G.lower I Y.symm X.symm U
  have:=G.thin h
  have:=G.thin l
  omega

theorem Grid.two_rows (G:Grid B₁) (I:i≠l) (A:B₁.tot i≤21) (B:B₁.tot l≤21):False:=by
  obtain ⟨h,X,Y⟩:=Trio.other I
  have Z:=G.thin h
  have U (u:F):B₁.hard h u≤6:=by
    by_cases P:0<B₁.hard h u
    · have:=G.lower Y X I P
      omega
    omega
  have E:B₁.tot h≤18:=by
    unfold Board.tot
    rw [Wing.sum3 _ 0]
    have:=U 0
    have:=U (0+1)
    have:=U (0-1)
    omega
  obtain ⟨u,Q⟩:=G.some i
  have:=G.lower I Y.symm X.symm Q
  omega

end Torus.Pencil.Arbor.Depth.Rift
