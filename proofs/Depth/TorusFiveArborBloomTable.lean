import TorusFiveArborBloomInit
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
structure Table (N:ℕ) (L:F→Quorum.Poll) (B:F→F→ℕ):Prop where
  child:∀i:F,Numbers N (L i) (B i)
  first:∀i l h u v w:F,i≠l→i≠h→l≠h→u≠v→u≠w→v≠w→
    0<(L i).win u→(L l).win v+(L h).seen w≤N
  last:∀i l h u v w:F,i≠l→i≠h→l≠h→u≠v→u≠w→v≠w→
    0<(L h).seen w→(L i).win u+(L l).win v≤N

variable {B₁:F→F→ℕ}

theorem Table.equal (G:Table N L B₁) (I:i≠l) (J:i≠h) (K:l≠h)
    (O:u≠v) (Y:u≠w) (Z:v≠w) (A:(Quorum.merge L).win w=0)
    (C:0<(L h).seen w):(L i).win u=(L l).win u:=by
  have S:=(G.child i).mass
  have T:=(G.child l).mass
  rw [Braid.row _ O Y Z,absent_row A] at S T
  have :=G.last i l h u v w I J K O Y Z C
  have :=G.last i l h v u w I J K O.symm Z Y C
  omega


theorem Table.small (G:Table N L B₁)
    (O:u≠v) (Y:u≠w) (Z:v≠w) (A:(Quorum.merge L).win w=0)
    (Q:0<(Quorum.merge L).win u) (R:0<(Quorum.merge L).win v):
    3*(Quorum.merge L).seen w≤3*N:=by
  change 3*(∑i:F,(L i).seen w)≤3*N
  have I:(0:F)≠1:=by decide
  have J:(0:F)≠2:=by decide
  have K:(1:F)≠2:=by decide
  rw [Braid.row _ I J K]
  refine triad _ _ _ _ _ _ ((G.child 0).room _) ((G.child 1).room _) ((G.child 2).room _)
    (G.equal K I.symm J.symm O Y Z A) (G.equal J I K.symm O Y Z A)
    (G.equal I J K O Y Z A) ?_
  intro E F₁
  have M (i:F):(L i).win u=(L 0).win u:=by
    rcases Trio.cases3 i with rfl|rfl|rfl
    · rfl
    · exact E.symm
    exact F₁.symm.trans E.symm
  have P (i:F):(L i).win u+(L i).win v=N:=by
    have H:=(G.child i).mass
    rwa [Braid.row _ O Y Z,absent_row A,add_zero] at H
  obtain ⟨l,U⟩:=winner Q
  obtain ⟨h,V⟩:=winner R
  rw [M] at U
  have W:=P h
  rw [M] at W
  have bound (i:F):3*(L i).seen w≤N:=by
    have X:=P i
    rw [M] at X
    exact (G.child i).few u v w O Y Z (by rwa [M]) (by omega) (absent_row A i)
  exact ⟨bound _,bound _,bound _⟩


end Torus.Pencil.Arbor.Depth.Bloom
