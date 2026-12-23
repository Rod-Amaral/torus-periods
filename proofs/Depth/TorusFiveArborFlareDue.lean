import TorusFiveArborBraidHeight
namespace Torus.Pencil.Arbor.Depth.Flare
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
open Torus.Pencil.Arbor.Depth.Braid Torus.Pencil.Arbor.Depth.Trine
variable {c:ℕ}

theorem due (L:Lip 3 z) (T:Tint 3 (t+1) t z f)
    (G:Path 0 d (t+1) z f u)
    (M:3^(t+1)<2*groupSize 3 (t+1) f u) (b:ℕ):
    ∃x<3^(t+1),f x=u ∧ (t+1)*3^t≤Duet.late (t+1) b d z x:=by
  have E:groupSize 3 (0+(t+1)) f u=3^0*groupSize 3 (t+1) f u:=by simp
  have K:0<groupSize 3 (t+1) f u:=by
    have H:0<3^t:=by positivity
    omega
  have A:Tint 3 (0+t+1) t z f:=by simpa using T
  have B:=Canopy.blocks (k:=0) L A u
  obtain ⟨x,X,C₁,W⟩:=Trail.block_price L G B E K b
  simp only [zero_add,pow_zero,one_mul, mul_zero,zero_mul,add_zero] at X W
  have R:=Torus.PrimeBudget.monotone (by decide:0<3) (t+1)
    (show 3^(t+1)/2≤groupSize 3 (t+1) f u-1 by omega)
  rw [Reserve.half_cost] at R
  exact ⟨x,X,C₁,by omega⟩

theorem charge (H:Feasible 3 (t+2) (2*(t+2)+c) z) (T:Tint 3 (t+2) (t+1) z f)
    (G:Path 0 (t+2) (t+1) (child z i) (f ∘ put i) u)
    (M:3^(t+1)<2*groupSize 3 (t+1) (f ∘ put i) u)
    (P:groupSize 3 (t+1) (f ∘ put i) u<groupSize 3 (t+2) f u):
    t+1≤2*c:=by
  have R:=(odd_index (by omega:1<t+2) (by decide:2<3)).trans (H.index_le (by omega))
  obtain ⟨x,X,Y,W⟩:=due (Lip.sub H.lip i) (T.down H.lip i) G M (c-1)
  have Z:PartialPrefix 3 (t+2) (t+2) z f u:=
    fun _ X C₁ _ Y C₂=>(T.diff X Y).mp (C₁.trans C₂.symm)
  have U:=Trine.late_charge H.lip Z (i:=i) X Y (c-1)
  rw [show t+1+1=t+2 by omega] at U
  have J:=Duet.late_limit (b:=c-1) (D:=t+2) H (by omega) (put_lt i X)
  rw [show c-1+1=c by omega,show t+1+1=t+2 by omega,pow_succ',mul_left_comm] at J
  by_contra! L
  have :=Nat.mul_le_mul_right (3^t) (show 2*c+1≤t+1 by omega)
  omega

end Torus.Pencil.Arbor.Depth.Flare
