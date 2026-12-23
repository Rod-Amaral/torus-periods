import TorusFiveArborQuorumFew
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

theorem Rules.scale (G:Rules N L):Scale (3*N) (merge L):=by
  constructor
  · change ∑u:F,∑i:F,(L i).win u=3*N
    rw [sum_comm]
    simp [(fun i=>(G.child i).mass),ZMod.card]
  · change ∑u:F,∑i:F,(L i).seen u=2*(3*N)
    rw [sum_comm]
    simp [(fun i=>(G.child i).total),ZMod.card]
    ring
  · intro u
    exact sum_le_sum (s:=univ) (fun i _=>(G.child i).small u)
  · intro u
    have X:=sum_le_sum (s:=univ) (fun i _=>(G.child i).room u)
    simpa [merge,ZMod.card] using X
  intro u v w I J K Q R
  have E:=G.omit I J K Q R
  exact ⟨E,G.small I J K E Q R⟩

theorem Scale.large (G:Scale N D):
    ∃u:F,4*N≤3*(D.win u+D.seen u):=by
  by_contra! L
  have I:(0:F)≠1:=by decide
  have J:(0:F)≠2:=by decide
  have K:(1:F)≠2:=by decide
  have S:=G.mass
  have T:=G.total
  rw [Braid.row _ I J K] at S T
  have :=L 0
  have :=L 1
  have :=L 2
  have :=G.small 0
  have :=G.small 1
  have :=G.small 2
  have H:=G.few 0 1 2 I J K
  have P:=G.few 0 2 1 J I K.symm
  have Q:=G.few 1 2 0 K I.symm J.symm
  by_cases X:0<D.win 0
  · by_cases Y:0<D.win 1
    · obtain ⟨_,_⟩:=H X Y
      omega
    by_cases Z:0<D.win 2
    · obtain ⟨_,_⟩:=P X Z
      omega
    omega
  by_cases Y:0<D.win 1
  · by_cases Z:0<D.win 2
    · obtain ⟨_,_⟩:=Q Y Z
      omega
    omega
  omega

end Torus.Pencil.Arbor.Depth.Quorum
