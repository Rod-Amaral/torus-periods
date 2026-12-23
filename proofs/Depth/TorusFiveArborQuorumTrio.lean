import TorusFiveArborQuorumSeal
namespace Torus.Pencil.Arbor.Depth.Quorum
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
variable {c:ℕ}
variable {L:F→Poll} {D:Poll}

theorem Rules.unique (G:Rules N L) (P:∀u:F,0<(merge L).win u)
    (Q:0<(L i).win u) (R:0<(L l).win v) (I:u≠v):i≠l:=by
  rintro rfl
  obtain ⟨w,W,Y⟩:=Trio.other I
  obtain ⟨h,H⟩:=winner (P w)
  exact H.ne' (G.seal I Y.symm W.symm Q R h)

theorem Rules.omit (G:Rules N L) (I:u≠v) (J:u≠w) (K:v≠w)
    (Q:0<(merge L).win u) (R:0<(merge L).win v):(merge L).win w=0:=by
  apply Nat.eq_zero_of_not_pos
  intro S
  have P:∀d:F,0<(merge L).win d:=by
    intro d
    rcases (by decide:∀u v w d:F,u≠v→u≠w→v≠w→d=u ∨ d=v ∨ d=w) u v w d I J K with
      rfl|rfl|rfl <;> assumption
  obtain ⟨i,X⟩:=winner Q
  obtain ⟨l,Y⟩:=winner R
  obtain ⟨h,Z⟩:=winner S
  have A:=G.last i l h u v w (G.unique P X Y I) (G.unique P X Z J)
    (G.unique P Y Z K) I J K (Z.trans_le ((G.child h).small w))
  have :=G.single P X
  omega

theorem absent_row (Z:(merge L).win w=0) (i:F):(L i).win w=0:=by
  have E:(L i).win w≤(merge L).win w:=single_le_sum
    (f:=fun i=>(L i).win w) (fun _ _=>Nat.zero_le _) (mem_univ i)
  omega

theorem Rules.equal (G:Rules N L) (I:i≠l) (J:i≠h) (K:l≠h)
    (O:u≠v) (Y:u≠w) (Z:v≠w) (A:(merge L).win w=0)
    (C:0<(L h).seen w):(L i).win u=(L l).win u:=by
  have S:=(G.child i).mass
  have T:=(G.child l).mass
  rw [Braid.row _ O Y Z,absent_row A] at S T
  have :=G.last i l h u v w I J K O Y Z C
  have :=G.last i l h v u w I J K O.symm Z Y C
  omega

end Torus.Pencil.Arbor.Depth.Quorum
