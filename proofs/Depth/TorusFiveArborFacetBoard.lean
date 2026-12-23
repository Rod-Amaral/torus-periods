import TorusFiveArborFacetInflate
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

theorem all3 (G:∀u:F,Charge 1 3 3 d f u z 2187) (Z:Stats 3 f D)
    (u:F):0<D.win u:=by
  obtain ⟨v,w,O,Y,X⟩:=Rift.others u
  by_contra! R
  have P (i:F):D.win i≤16:=by
    have J:=Z.count i
    norm_num only at J
    have :=Z.stat.small i
    have :=each3 (G i)
    omega
  have Q:=Z.stat.mass
  rw [Braid.row _ O Y X] at Q
  have :=P v
  have :=P w
  have A:=Z.stat.few v w u X O.symm Y.symm (by omega) (by omega) (by omega)
  have :=Z.stat.full u
  have N:=Z.count u
  norm_num only at N
  have :=each3 (G v)
  have :=each3 (G w)
  have E:=Wave.balance f 4
  rw [Braid.row _ O Y X] at E
  omega


noncomputable def board3 (L:F→Quorum.Poll) (f:ℕ→F):Rift.Board:=
  ⟨fun i=>(L i).win,fun i=>(L i).seen,fun i=>solidCount 2 (f ∘ put i)⟩

theorem thin3 (G:∀u:F,Charge 1 3 3 d f u z 2187) (i:F):
    (board3 L f).tot i≤3:=by
  have E:=(upper3 G i 0).2
  have K:=(upper3 G i 1).2
  have R:=(upper3 G i 2).2
  have A:=Wave.balance f 4
  change (∑u:F,solidCount 2 (f ∘ put i) u)≤3
  rw [Braid.row _ (by decide:(0:F)≠1) (by decide:(0:F)≠2) (by decide:(1:F)≠2)] at A ⊢
  omega

theorem mini3 (G:∀u:F,Charge 1 3 3 d f u z 2187) (J:4≤d)
    (P:∀i:F,Stats 2 (f ∘ put i) (L i)):Mini (board3 L f):=by
  have H:Feasible 3 6 (6+(3+d+1)) z:=(G 0).good
  have T:Tint 3 6 3 z f:=(G 0).tint
  have Z (u:F):Gain 6 4 z f u:=lower_gain (G u).gain J
  have B:=rows (a:=2) (k:=2) H T Z P
  have D:=Bloom.join P B
  refine ⟨fun i=>(P i).stat.mass,fun i=>(P i).stat.total,fun i=>(P i).stat.small,
    ?_,fun i=>(P i).stat.full,thin3 G,?_,fun u=>Quorum.winner (all3 G D u),?_,B.first,?_⟩
  · intro i u
    have :=(P i).stat.small u
    have W:=(P i).count u
    norm_num only at W
    have :=(upper3 G i u).1
    change (L i).win u≤7
    omega
  · intro u i
    have E:= (upper3 G i u).2
    rw [Duet.sizes (m:=3)] at E
    simpa only [board3,fun l=>(P l).count u] using E
  · have V:ConstantClass 4 3 f:=by
      by_contra S
      obtain ⟨u,Q⟩:=large_color (k:=2) H T Z S
      rw [Refract.scale (k:=2) H.lip T] at Q
      have :=each3 (G u)
      norm_num only at Q
      omega
    obtain ⟨u,U⟩:=Rift.frozen_hard V
    obtain ⟨i,E⟩:=Quota.contains U
    exact ⟨i,u,E⟩
  intro i l h u v w I J K O Y W E
  have S:4≤6:=by decide
  exact tiles (a:=2) (view S le_rfl H T Z) (trim_tint T S) (fun u=>shorten (Z u) S)
    I J K O Y W E ((P l).seen v) ((P h).seen w)

end Torus.Pencil.Arbor.Depth.Facet
