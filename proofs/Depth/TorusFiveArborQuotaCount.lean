import TorusFiveArborQuotaStart
namespace Torus.Pencil.Arbor.Depth.Quota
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
open Torus.Pencil.Arbor.Depth.Bloom Torus.Pencil.Arbor.Depth.Reserve

theorem triples (a:ℕ) (f:ℕ→F) (u:F):3*solidCount a f u≤groupSize 3 (a+1) f u:=by
  induction a generalizing f with
  | zero=>
    rw [solidCount]
    split
    · rename_i S
      have E:groupSize 3 1 f u=3:=by
        rw [groupSize,filter_true_of_mem (fun x X=>S x (mem_range.mp X)),card_range]
        rfl
      exact E.ge
    simp
  | succ a ih=>
    rw [solidCount,sizes,mul_sum]
    exact sum_le_sum (fun i _=>ih _)

theorem part (a:ℕ) (f:ℕ→F) (u:F) (i:F):
    solidCount a (f ∘ put i) u≤solidCount (a+1) f u:=by
  conv_rhs => rw [solidCount]
  exact single_le_sum (f:=fun i:F=>solidCount a (f ∘ put i) u) (fun _ _=>Nat.zero_le _) (mem_univ i)

theorem contains (J:0<solidCount (a+1) f u):∃i:F,0<solidCount a (f ∘ put i) u:=by
  by_contra! R
  rw [solidCount] at J
  exact J.ne' (sum_eq_zero (fun i _=>Nat.eq_zero_of_le_zero (R i)))

theorem Bill.three (G:Bill d 0 f u z p) (J:0<solidCount 0 f u):3≤p:=by
  rw [solidCount] at J
  split at J
  · rename_i S
    obtain ⟨x,X,U,K⟩:=Reserve.start (k:=0) (b:=1) G.good G.gain S
    have :=G.room x X U
    norm_num [Reserve.penalty] at K
    norm_num only at this
    omega
  omega

theorem Bill.nine (G:Bill d 1 f u z p) (J:0<solidCount 1 f u):
    groupSize 3 2 f u+6≤p:=by
  obtain ⟨i,X⟩:=contains J
  have K:=triples 0 (f ∘ put i) u
  have E:groupSize 3 1 (f ∘ put i) u≤3:=group_le
  norm_num only at K
  obtain ⟨q,G₁,V⟩:=G.row (i:=i) (by norm_num only;omega)
  have :=G₁.three X
  norm_num only at V
  omega

end Torus.Pencil.Arbor.Depth.Quota
