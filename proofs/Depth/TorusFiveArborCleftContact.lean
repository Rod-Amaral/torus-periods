import TorusFiveArborCleftTwins
namespace Torus.Pencil.Arbor.Depth.Cleft
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem reflect729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (I:i≠l) (K:B-A=r*(l-i)) (R:r≠0)
    (X:x<729) (Y:y<729) (C:(x:F)=i)
    (E:Exact 3 4 ((y:ℤ)-x)) (Z:matchAt 3 5 4 r ((y:ℤ)-x) (z y-z x))
    (W:∀w<243,f (put l w)=A ∨ f (put l w)=B):
    ∃h:F,∀j:F,j≠h → Solid 3 4 ((f ∘ put l) ∘ put j) A:=by
  obtain ⟨k,_,D⟩:=Reciprocal.nine729 H T S I K R X Y C E Z W
  have P:Solid 3 4 ((f ∘ put l) ∘ put (k:F)) A:=by
    intro w M
    apply D _ (put_lt _ M)
    change put (k:F) w%3=k%3
    rw [put,Nat.add_mul_mod_self_left,ZMod.val_natCast,Nat.mod_mod]
  obtain ⟨h,Q,_,_,V₁⟩:=two_blocks729 H T P
  exact ⟨h,fun j J _ X₁=>(V₁ j _ X₁).resolve_right (fun L=>J L.1)⟩

theorem cover729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (I:i≠l) (K:B-A=r*(l-i)) (R:r≠0)
    (X:x<729) (Y:y<729) (C:(x:F)=i)
    (E:Exact 3 4 ((y:ℤ)-x)) (Z:matchAt 3 5 4 r ((y:ℤ)-x) (z y-z x))
    (W:∀w<243,f (put l w)=A ∨ f (put l w)=B):
    162≤groupSize 3 5 (f ∘ put l) A:=by
  obtain ⟨h,V₁⟩:=reflect729 H T S I K R X Y C E Z W
  obtain ⟨a,b,M,N,L⟩:=Rift.others h
  have D:=Braid.row (fun j=>groupSize 3 4 ((f ∘ put l) ∘ put j) A) M N L
  rw [Duet.sizes (m:=4),D,full_size (V₁ a M.symm),full_size (V₁ b N.symm)]
  omega

end Torus.Pencil.Arbor.Depth.Cleft
