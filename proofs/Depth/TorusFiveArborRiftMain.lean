import TorusFiveArborRiftExtremes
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

theorem grid (L₁:6≤d) (H:Feasible 3 6 (6+(1+d+1)) z) (T:Tint 3 6 5 z f)
    (G:∀u:F,Gain 6 d z f u) (P:∀i:F,Stats 4 (f ∘ put i) (L i)):Grid (make L f):=by
  have B:=Bloom.borders (a:=4) H T (fun u=>Chord.lower_gain (G u) L₁) P
  have D:=Bloom.join P B
  refine ⟨fun i=>(P i).stat.mass,fun i=>(P i).stat.total,
    fun i=>(P i).stat.small,fun i u=>(row_values H G (P i) u).1,
    fun i u=>(row_values H G (P i) u).2,row_total H G,vertical H G P,
    fun u=>Quorum.winner (all_win H G D u),one_hard L₁ H T G,B.first,?_⟩
  intro i l h u v w I J K O Y Z E
  exact Bloom.cover H T (fun u=>Chord.lower_gain (G u) L₁) I J K O Y Z E ((P l).seen v) ((P h).seen w)

theorem excluded (L₁:6≤d) (H:Feasible 3 6 (6+(1+d+1)) z) (T:Tint 3 6 5 z f)
    (G:∀u:F,Gain 6 d z f u):False:=by
  have E (i:F):∃D:Quorum.Poll,Stats 4 (f ∘ put i) D:=
    Bloom.statistics (H.restrict i) (T.down H.lip i)
      (fun u=>Chord.lower_gain ((G u).down i) (by omega))
  choose L P using E
  exact (grid L₁ H T G P).absurd

theorem no_gain (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (G:∀u:F,Gain 6 6 z f u):False:=excluded (d:=6) (by decide) H T G

end Torus.Pencil.Arbor.Depth.Rift
