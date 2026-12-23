import TorusFiveArborQuorumPoll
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

theorem Rules.seal (G:Rules N L) (I:u≠v) (J:u≠w) (K:v≠w)
    (Q:0<(L i).win u) (R:0<(L i).win v) (l:F):(L l).win w=0:=by
  by_cases X:i=l
  · subst l
    exact ((G.child i).few u v w I J K Q R).1
  obtain ⟨h,Y,Z⟩:=Trio.other X
  apply Nat.eq_zero_of_not_pos
  intro S
  have E:=(G.child i).pair I J K Q R
  have A:=G.first l i h w u v (Ne.symm X) Y.symm Z.symm J.symm K.symm I S
  have B:=G.first l i h w v u (Ne.symm X) Y.symm Z.symm K.symm J.symm I.symm S
  have T:=(G.child h).avoid I J K (by omega)
  have V:=G.first i l h u v w X Z.symm Y.symm I J K Q
  have U:=G.first i l h v u w X Z.symm Y.symm I.symm K J R
  have H:=(G.child l).solo I J K (by omega) (by omega)
  have M:=G.last i l h u w v X Z.symm Y.symm J I K.symm
  have O:=G.last i l h v w u X Z.symm Y.symm K I.symm J.symm
  have D:=(G.child h).total
  rw [Braid.row _ I J K] at D
  omega

def merge (L:F→Poll):Poll:=
  ⟨fun u=>∑i:F,(L i).win u,fun u=>∑i:F,(L i).seen u⟩

theorem winner (Q:0<(merge L).win u):∃i:F,0<(L i).win u:=by
  by_contra! P
  have R:(merge L).win u=0:=sum_eq_zero (s:=univ) (fun i _=>Nat.eq_zero_of_le_zero (P i))
  omega

theorem Rules.single (G:Rules N L) (P:∀u:F,0<(merge L).win u)
    (Q:0<(L i).win u):(L i).win u=N:=by
  obtain ⟨v,w,I,J,K⟩:∃v w:F,u≠v ∧ u≠w ∧ v≠w:=
    (by decide:∀u:F,∃v w:F,u≠v ∧ u≠w ∧ v≠w) u
  obtain ⟨l,X⟩:=winner (P v)
  obtain ⟨h,Y⟩:=winner (P w)
  apply (G.child i).solo K I.symm J.symm
  · apply Nat.eq_zero_of_not_pos
    intro R
    exact Y.ne' (G.seal I J K Q R h)
  apply Nat.eq_zero_of_not_pos
  intro R
  exact X.ne' (G.seal J I K.symm Q R l)

end Torus.Pencil.Arbor.Depth.Quorum
