import TorusFiveArborFacetActive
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

def inflate (B:Board):Board:=
  ⟨fun i u=>9*B.win i u,fun i u=>9*B.seen i u,fun i u=>9*B.hard i u⟩

theorem Mini.column (G:Mini B₁) (u:F):(∑i:F,B₁.weight i u)≤33:=by
  have E:=G.bill u 0
  have K:=G.bill u 1
  have L:=G.bill u 2
  simp only [Board.weight,Wing.sum3 _ 0,zero_add,show (0:F)-1=2 by decide] at E K L ⊢
  omega

theorem Mini.expand (G:Mini B₁):Rift.Grid (inflate B₁):=by
  constructor
  · intro i
    simp only [inflate,←mul_sum,G.mass]
    rfl
  · intro i
    simp only [inflate,Board.tot,←mul_sum,←mul_add]
    exact congrArg (fun x:ℕ=>9*x) (G.total i)
  · exact fun i u=>Nat.mul_le_mul_left 9 (G.small i u)
  · intro i u
    have :=G.light_win i u
    change 9*B₁.win i u≤59
    omega
  · intro i u
    have :=G.light_cell i u
    change 9*B₁.hard i u≤21
    omega
  · intro i
    simp only [Board.tot,inflate,←mul_sum]
    exact (Nat.mul_le_mul_left 9 (G.thin i)).trans (by decide)
  · intro u
    have E (i:F):(inflate B₁).weight i u=9*B₁.weight i u:=by
      simp only [Board.weight,inflate,mul_add]
      ring
    simp only [E,←mul_sum]
    exact (Nat.mul_le_mul_left 9 (G.column u)).trans (by decide)
  · intro u
    obtain ⟨i,X⟩:=G.all u
    exact ⟨i,Nat.mul_pos (by decide:0<9) X⟩
  · obtain ⟨i,u,U⟩:=G.any
    exact ⟨i,u,Nat.mul_pos (by decide:0<9) U⟩
  · intro i l h u v w I J K O Y W E
    simp only [inflate] at E ⊢
    have :=G.first i l h u v w I J K O Y W (by omega)
    omega
  intro i l h u v w I J K O Y W E
  simp only [inflate] at E ⊢
  have :=G.cover i l h u v w I J K O Y W (by omega)
  omega

end Torus.Pencil.Arbor.Depth.Facet
