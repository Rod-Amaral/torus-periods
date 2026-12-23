import TorusFiveArborBloomTable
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

variable {B₁:F→F→ℕ}

theorem Table.complete (G:Table N L B₁):
    Numbers (3*N) (Quorum.merge L) (fun u=>∑i:F,B₁ i u):=by
  constructor
  · change ∑u:F,∑i:F,(L i).win u=3*N
    rw [sum_comm]
    simp [(fun i=>(G.child i).mass),ZMod.card]
  · change (∑u:F,∑i:F,(L i).seen u)+(∑u:F,∑i:F,B₁ i u)=2*(3*N)
    have E:=sum_congr (s₁:=univ) rfl (fun i _=>(G.child i).total)
    rw [sum_add_distrib,sum_comm,sum_comm (f:=fun i u=>B₁ i u)] at E
    simpa [ZMod.card,mul_left_comm 2] using E
  · exact fun _=>sum_le_sum (s:=univ) (fun i _=>(G.child i).small _)
  · intro u
    have X:=sum_le_sum (s:=univ) (fun i _=>(G.child i).room u)
    simpa [Quorum.merge,ZMod.card] using X
  · exact fun _=>sum_le_sum (s:=univ) (fun i _=>(G.child i).full _)
  exact fun _ _ _ I J K Q R A=>G.small I J K A Q R

theorem join (H:∀i:F,Stats a (f ∘ put i) (L i))
    (G:Table (3^a) L (fun i=>solidCount a (f ∘ put i))):
    Stats (a+1) f (Quorum.merge L):=by
  constructor
  · rw [pow_succ']
    exact G.complete
  · exact fun u=>Quorum.Pack.join (fun i=>(H i).win u)
  · exact fun u=>Quorum.Pack.join (fun i=>(H i).seen u)
  intro u
  rw [sizes,solidCount]
  unfold Quorum.merge
  simp only [←sum_add_distrib]
  exact sum_congr rfl (fun i _=>(H i).count u)

end Torus.Pencil.Arbor.Depth.Bloom
