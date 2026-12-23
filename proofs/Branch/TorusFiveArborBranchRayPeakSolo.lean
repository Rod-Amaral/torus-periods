import TorusFiveArborBranchRayPeakSpend
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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


def sky (z:ℕ→ℤ) (i:F):ℕ→F:=tint 3 5 z ∘ put i

structure Solo (z:ℕ→ℤ) (f:ℕ→F) (A B i:F):Prop where
  node:Node 4 z f A B
  all:Solid 3 4 (f ∘ put i) A
  outer:∀l:F,l≠i → ∃y<3^4,f (put l y)=B
  budget:Flow.Budget 3 4 2 5 5 z

theorem Solo.good (G:Solo z f A B i):Feasible 3 4 12 (child z i):=
  G.node.good.restrict i

theorem Solo.fee (G:Solo z f A B i):Flow.Budget 3 3 3 4 5 (child z i):=
  G.budget.down G.node.good (prefix_tint G.node.tint) i

theorem Solo.color (G:Solo z f A B i):Tint 3 4 4 (child z i) (sky z i):=by
  intro u U v Y
  have E:=(G.node.tint.diff (put_lt i U) (put_lt i Y)).mp ((G.all _ U).trans (G.all _ Y).symm)
  obtain ⟨w,Q,R⟩:=tint_diff (p:=3) E
  have W:w ≡ (tint 3 5 z (put i v)).val - ((tint 3 5 z (put i u)).val:ℤ) [ZMOD (3:ℤ)]:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_eq_intCast_iff]
    simpa using R
  rw [dy G.node.good.lip] at Q
  norm_num at Q
  have K:child z i v-child z i u=3^4*w:=by norm_num;omega
  rw [K,pow_succ]
  exact W.mul_left'

theorem Solo.edge (G:Solo z f A B i) (R:r≠0) (X:x<3^4):
    load 4 4 r (child z i) x<27:=by
  obtain ⟨l,L,y,Y,E⟩:=Visible.of_common G.node.ne G.outer r R
  have K:=anchor_count G.node.tint (i:=i) X (G.all _ X) L (r:=r) (U₀:=f (put l y))
    (by linear_combination -E)
  have D:0<groupSize 3 4 (f ∘ put l) (f (put l y)):=card_pos.mpr
    ⟨y,mem_filter.mpr ⟨mem_range.mpr Y,rfl⟩⟩
  have P:=load_any (d:=4) G.node.good.free (put_lt i X) R
  rw [load_step G.node.good.lip] at P
  norm_num at P;omega

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
