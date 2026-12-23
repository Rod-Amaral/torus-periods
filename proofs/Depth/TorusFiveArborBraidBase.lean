import TorusFiveArborBraidExclude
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

theorem bands (H:Feasible 3 3 (b+4) z) (Q:¬Quiet 3 3 z)
    (E:Account 3 3 b 2 z C) (T:Tint 3 3 2 z f) (B:3≤b) (u:F):
    groupSize 3 3 f u=0 ∨ (12≤groupSize 3 3 f u ∧ groupSize 3 3 f u≤15):=by
  by_cases P:groupSize 3 3 f u=0
  · exact .inl P
  obtain ⟨g,Z,J⟩:=colored (Globe.first H E Q B).1
  obtain ⟨j,U,R⟩:=Wave.present_iff.mpr (Nat.pos_of_ne_zero P)
  have D:groupSize 3 3 g (g j)=groupSize 3 3 f u:=by
    unfold groupSize
    congr 1
    apply filter_congr
    intro x X
    rw [←R,Z.diff (mem_range.mp X) U,T.diff (mem_range.mp X) U]
  rw [←D,Wave.measure Z J C]
  exact (Wave.summary27 H E Q B).1.2.2.1 _

theorem base (H:Feasible 3 3 (3+(b+1)) z) (Q:¬Quiet 3 3 z)
    (E:Account 3 3 b 2 z C) (T:Tint 3 3 2 z f):∃w:F,Two 2 f w:=by
  have B:=Wave.supported (a:=0) H
  rw [show 3+(b+1)=b+4 by omega] at H
  have Z:=bands H Q E T B
  have S:=Wave.balance f 3
  have O:∃w:F,groupSize 3 3 f w=0:=by
    by_contra! G
    rw [Wing.sum3 _ 0] at S
    have:=(Z 0).resolve_left (G _)
    have:=(Z (0+1)).resolve_left (G _)
    have:=(Z (0-1)).resolve_left (G _)
    omega
  obtain ⟨w,W⟩:=O
  refine ⟨w,W,?_,?_⟩
  · intro u U
    change 9<groupSize 3 3 f u
    rw [Wing.sum3 _ w] at S
    have:=Z (w+1)
    have:=Z (w-1)
    have J:∀u w:F,u≠w→u=w+1 ∨ u=w-1:=by decide
    rcases J _ _ U with rfl|rfl <;> omega
  intro u U i l
  obtain ⟨v,V,Y⟩:=Trio.other U
  have A:Binary 3 f u v:=by
    intro x X
    have K:∀u v w h:F,u≠v→u≠w→v≠w→h≠w→h=u ∨ h=v:=by decide
    apply K _ _ _ _ Y.symm U V
    intro L
    exact (Wave.present_iff.mp (show Present 3 3 f w from ⟨x,X,L⟩)).ne' W
  have R:Tint 3 1 0 (child (child z i) l) ((f ∘ put i) ∘ put l):=
    (T.down H.lip i).down (Lip.sub H.lip i) l
  apply split_leaf (Lip.sub (Lip.sub H.lip i) l) R ((A.down i).down l) Y.symm
  rintro ⟨x,_,K⟩
  obtain ⟨j,o,N⟩:=Early.live H E Q B (Globe.first H E Q B).1 i l
  apply N
  exact (Globe.root_iff R j o).mp ((K _ (Trio.val_lt j) (by simp)).trans
    (K _ (Trio.val_lt o) (by simp)).symm)

end Torus.Pencil.Arbor.Depth.Braid
