import TorusFiveArborBloomCover
namespace Torus.Pencil.Arbor.Depth.Bloom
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
open Torus.Pencil.Arbor.Depth.Chord

theorem borders (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (G:∀u:F,Gain (a+2) (d+1) z f u) (E:∀i:F,Stats a (f ∘ put i) (L i)):
    Table (3^a) L (fun i=>solidCount a (f ∘ put i)):=by
  refine ⟨fun i=>(E i).stat,?_,?_⟩
  · intro i l h u v w I J K O Y Z P
    obtain ⟨x,X⟩:=((E i).win u).point P
    exact compare_rows H T G I J K O Y Z X ((E l).win v) ((E h).seen w) (.inl rfl)
  intro i l h u v w I J K O Y Z P
  obtain ⟨x,X⟩:=((E h).seen w).point P
  exact compare_rows H T G J.symm K.symm I Y.symm Z.symm O X ((E i).win u) ((E l).win v) (.inr rfl)

theorem statistics (H:Feasible 3 (a+1) n z) (T:Tint 3 (a+1) a z f)
    (G:∀u:F,Gain (a+1) (a+1) z f u):
    ∃D:Quorum.Poll,Stats a f D:=by
  induction a generalizing n z f with
  | zero=>exact initial H T
  | succ a ih=>
    have H₁:=H.raise_height (Nat.le_succ n)
    have E (i:F):∃D:Quorum.Poll,Stats a (f ∘ put i) D:=
      ih (H₁.restrict i) (T.down H.lip i)
        (fun u=>lower_gain ((G u).down i) (by omega))
    choose L P using E
    exact ⟨_,join P (borders H T G P)⟩

end Torus.Pencil.Arbor.Depth.Bloom
