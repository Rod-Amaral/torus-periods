import TorusFiveArborRefractSmall
namespace Torus.Pencil.Arbor.Depth.Refract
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

noncomputable def triple (L:F→Quorum.Poll) (f:ℕ→F):Rift.Board:=
  ⟨fun i u=>3*(L i).win u,fun i u=>3*(L i).seen u,
    fun i u=>3*solidCount 3 (f ∘ put i) u⟩

theorem grid4 (G:∀u:F,Charge 0 4 2 d f u z 1701) (J:5≤d)
    (P:∀i:F,Stats 3 (f ∘ put i) (L i)):Rift.Grid (triple L f):=by
  have H:Feasible 3 6 (6+(2+d+1)) z:=(G 0).good
  have T:Tint 3 6 4 z f:=(G 0).tint
  have Z (u:F):Gain 6 5 z f u:=lower_gain (G u).gain J
  have B:=rows (a:=3) (k:=1) H T Z P
  have D:=Bloom.join P B
  constructor
  · intro i
    simp only [triple,←mul_sum,(P i).stat.mass]
    rfl
  · intro i
    simp only [triple,Board.tot,←mul_sum,←mul_add,(P i).stat.total]
    rfl
  · exact fun i u=>Nat.mul_le_mul_left 3 ((P i).stat.small u)
  · intro i u
    have :=(cells G (P i) u).1
    change 3*(L i).win u≤59
    omega
  · intro i u
    exact Nat.mul_le_mul_left 3 (cells G (P i) u).2
  · intro i
    simp only [Board.tot,triple,←mul_sum]
    exact Nat.mul_le_mul_left 3 (horiz (L:=L) G i)
  · intro u
    have E (i:F):(triple L f).weight i u=3*(small_board L f).weight i u:=by
      simp only [Board.weight,triple,small_board,mul_add]
    simp only [E,←mul_sum]
    exact Nat.mul_le_mul_left 3 (vert G P u)
  · intro u
    obtain ⟨i,X⟩:=Quorum.winner (all4 G D u)
    exact ⟨i,Nat.mul_pos (by decide:0<3) X⟩
  · have V:ConstantClass 5 4 f:=by
      by_contra S
      obtain ⟨u,Q⟩:=large_color (k:=1) H T Z S
      rw [scale (k:=1) H.lip T] at Q
      have :=each4 (G u)
      norm_num only at Q
      omega
    obtain ⟨u,U⟩:=Rift.frozen_hard V
    obtain ⟨i,E⟩:=Quota.contains U
    exact ⟨i,u,Nat.mul_pos (by decide:0<3) E⟩
  · intro i l h u v w I J K O Y W E
    simp only [triple] at E ⊢
    have :=B.first i l h u v w I J K O Y W (by omega)
    norm_num only at this
    omega
  intro i l h u v w I J K O Y W E
  simp only [triple] at E ⊢
  have S:5≤6:=by decide
  have F₁:=tiles (a:=3) (view S le_rfl H T Z) (trim_tint T S) (fun u=>shorten (Z u) S)
    I J K O Y W (by omega) ((P l).seen v) ((P h).seen w)
  norm_num only at F₁
  omega

end Torus.Pencil.Arbor.Depth.Refract
