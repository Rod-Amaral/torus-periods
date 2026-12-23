import TorusFiveArborRefractBase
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

theorem Charge.side (G:Charge 0 3 b d f u z p) (J:0<solidCount 2 (f ∘ put i) u):
    3*groupSize 3 4 f u+432+18*solidCount 2 (f ∘ put i) u≤p:=by
  have K:=Quota.triples 2 (f ∘ put i) u
  norm_num only at K
  obtain ⟨q,G₁,V⟩:=G.row (i:=i) (by norm_num only;omega)
  have :=G₁.middle J
  norm_num only at V
  omega

theorem Charge.total (G:Charge 0 3 b d f u z p) (J:0<solidCount 3 f u):
    3*groupSize 3 4 f u+432+6*solidCount 3 f u≤p:=by
  obtain ⟨i,X⟩:=Quota.contains J
  have E:=G.side X
  have L (l:F):3*groupSize 3 4 f u+432+18*solidCount 2 (f ∘ put l) u≤p:=by
    by_cases Y:0<solidCount 2 (f ∘ put l) u
    · exact G.side Y
    omega
  have :=L 0
  have :=L 1
  have :=L 2
  rw [Quota.tree_sum]
  omega

theorem digit_bound :∀x:Fin 82,39≤x.val→
    567+x.val<53+(3*Torus.PrimeBudget.cost 3 4 (x.val-1)+243):=by decide +kernel

theorem digit_plain :∀x:Fin 39,36≤x.val→
    567+x.val+5*x.val≤270+(3*Torus.PrimeBudget.cost 3 4 (x.val-1)+243):=by decide +kernel

theorem Charge.limit (G:Charge 0 3 b d f u z p) (P:53≤N) (Q:N≤95)
    (J:N+p≤567+groupSize 3 4 f u):
    groupSize 3 4 f u≤38 ∧ N+5*groupSize 3 4 f u+16*solidCount 3 f u≤270:=by
  have E:groupSize 3 4 f u≤81:=group_le
  have V:groupSize 3 4 f u≤38:=by
    by_contra! R
    have H:=digit_bound ⟨_,Nat.lt_succ_of_le E⟩ R
    simp only at H
    have D:=G.cost (by norm_num only;omega)
    norm_num [Reserve.penalty] at D
    omega
  refine ⟨V,?_⟩
  by_cases K:0<solidCount 3 f u
  · have :=G.total K
    have L:=Quota.triples 3 f u
    norm_num only at L
    omega
  by_cases S:36≤groupSize 3 4 f u
  · have H:=digit_plain ⟨_,Nat.lt_succ_of_le V⟩ S
    simp only at H
    have D:=G.cost (by norm_num only;omega)
    norm_num [Reserve.penalty] at D
    omega
  omega

end Torus.Pencil.Arbor.Depth.Refract
