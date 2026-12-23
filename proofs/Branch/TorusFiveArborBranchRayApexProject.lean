import TorusFiveArborBranchRayApexBlock
namespace Torus.Pencil.Arbor.Depth.BranchRay.Apex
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

theorem Block.transfer (G:Block z f A B i l x) (Y:y<27) (W:w<27)
    (V:(3:ℤ)^j∣(w:ℤ)-y ∧
      matchAt 3 d j r ((w:ℤ)-y) (lower z i w-lower z i y)):
    (3:ℤ)^(j+1)∣(put i w:ℤ)-put i y ∧
      matchAt 3 (d+1) (j+1) r ((put i w:ℤ)-put i y) (z (put i w)-z (put i y)):=by
  rw [dx,G.diff Y W,pow_succ']
  refine ⟨mul_dvd_mul_left _ V.1,?_⟩
  rw [matchAt,show j+1+1+(d+1)=2+(j+1+d) by omega,pow_add _ 2,
    show (↑(3:ℕ):ℤ)^(d+1)*r.val*(↑(3:ℕ)*((w:ℤ)-y))=
      ↑(3:ℕ)^2*(↑(3:ℕ)^d*r.val*((w:ℤ)-y)) by rw [pow_succ];ring]
  exact Int.ModEq.mul_left' V.2

theorem Block.project (G:Block z f A B i l x)
    (D:d=3 ∨ d=2 ∧ A-B=r*(i-l)) (R:r≠0)
    (Y:y<27) (J:j<3) (S:U⊆range 27)
    (V:∀w∈U,(3:ℤ)^j∣(w:ℤ)-y ∧
      matchAt 3 d j r ((w:ℤ)-y) (lower z i w-lower z i y)):
    U.card≤3^(3-(j+1)):=by
  have P:U.image (put i)⊆range (3^4):=by
    intro w W
    obtain ⟨u,T,rfl⟩:=mem_image.mp W
    exact mem_range.mpr (put_lt i (mem_range.mp (S T)))
  have L:∀w∈U.image (put i),(3:ℤ)^(j+1)∣(w:ℤ)-put i y ∧
      matchAt 3 (d+1) (j+1) r ((w:ℤ)-put i y) (z w-z (put i y)):=by
    intro w W
    obtain ⟨u,T,rfl⟩:=mem_image.mp W
    exact G.transfer Y (mem_range.mp (S T)) (V _ T)
  rw [←card_image_of_injective U (put_injective i),
    show 3-(j+1)=4-(j+1+1) by omega]
  rcases D with rfl|⟨rfl,D⟩
  · exact G.node.shield 4 (by decide) (by decide) r R _ (put_lt (a:=3) i Y) (G.all _ Y)
      (j+1) (by omega) _ P L
  obtain ⟨E,K⟩:=aim G.node.tint (I:=i) (L:=l) Y G.ext (G.all _ Y) G.opp D G.ne
  exact projection G.node.good.free (put_lt (a:=3) l G.ext) E R K (by omega) (by omega) P L
end Torus.Pencil.Arbor.Depth.BranchRay.Apex
