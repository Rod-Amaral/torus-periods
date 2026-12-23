import TorusFiveArborBraidTwin
namespace Torus.Pencil.Arbor.Depth.Braid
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

theorem apart (V:Binary a f u v) (K:w≠u) (J:w≠v):groupSize 3 a f w=0:=by
  by_contra Z
  obtain ⟨x,X,W⟩:=Wave.present_iff.mpr (Nat.pos_of_ne_zero Z)
  rcases V x X with E|E
  · exact K (W.symm.trans E)
  exact J (W.symm.trans E)

theorem one_ray (V:Binary 2 f u v) (N:u≠v)
    (S:Split 0 u 1 f) (M:5≤groupSize 3 2 f u)
    (Q:groupSize 3 1 (f ∘ put i) u=2):
    ∃r:F,r≠0 ∧ beam (Wave.matrix 1 f) i u r=1:=by
  have E:∀j:F,groupSize 3 1 (f ∘ put j) u=1 ∨ groupSize 3 1 (f ∘ put j) u=2:=by
    intro j
    have H:=S.down j
    rw [Split] at H
    exact H
  rw [row_sum (i:=i) _ f u (by decide:(0:F)≠1)] at M
  have K:=E (i+1)
  have L:=E (i-1)
  have Z:∀x y:F,x≠y→x+(x-y)≠x ∧ x+(x-y)≠y ∧ x-(y-x)≠x ∧ x-(y-x)≠y:=by decide
  obtain ⟨Z₁,Z₂,Z₃,Z₄⟩:=Z u v N
  by_cases C:groupSize 3 1 (f ∘ put (i+1)) u=2
  · refine ⟨v-u,sub_ne_zero.mpr N.symm,?_⟩
    rw [beam,Wave.matrix,Wave.matrix,show u+(v-u)=v by ring,apart (V.down _) Z₃ Z₄]
    have:=(V.down (i+1)).total N
    norm_num only at this
    omega
  refine ⟨u-v,sub_ne_zero.mpr N,?_⟩
  rw [beam,Wave.matrix,Wave.matrix,sub_sub_cancel,apart (V.down _) Z₁ Z₂]
  have:=(V.down (i-1)).total N
  norm_num only at this
  omega

end Torus.Pencil.Arbor.Depth.Braid
