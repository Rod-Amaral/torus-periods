import TorusFiveArborBranchRayMatrixExcess
namespace Torus.Pencil.Arbor.Depth.BranchRay.Matrix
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

abbrev uniform54 (M:F→F→ℕ):Prop:=
  ∃u v:F,u≠v ∧ ∀j k:F,M j k=if k=u then 5 else if k=v then 4 else 0

abbrev cyclic441 (M:F→F→ℕ) (s:F):Prop:=
  ∃u:F,∀j k:F,M j k=if k=u-s*j then 1 else 4

abbrev unequal (M:F→F→ℕ) (r:F):Prop:=
  ∃h u:F,∀j k:F,M j k=
    if j=h then (if k=u then 1 else 4)
    else if k=u then 5 else if k=u+r*(j-h) then 4 else 0

abbrev lower (M:F→F→ℕ) (r:F) (n:ℕ):Prop:=
  ∃j k:F,0<M j k ∧ n≤rays M j k r

abbrev classification (M:F→F→ℕ) (r:F):Prop:=
  (uniform54 M ∧ lower M r 5 ∧ lower M (-r) 5) ∨
    (cyclic441 M 0 ∧ lower M r 8 ∧ lower M (-r) 8) ∨
    (cyclic441 M r ∧ lower M r 8 ∧ lower M (-r) 8) ∨
    (unequal M r ∧ lower M r 8 ∧ lower M (-r) 9)

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem profiles:∀a∈labels,∀b∈labels,∀r:F,r≠0 →
    let M:=readrow a b r
    label (M 2)∈labels →
    (∀j u:F,0<M j u → rays M j u (-r)≤9) →
    (∀u:F,¬∀j:F,M j u=6) → classification M r:=by decide +kernel

theorem Clan.profile (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)):
    classification (matrix (next z i) 2) r:=by
  have K:=profiles _ (G.rows 0).1 _ (G.rows 1).1 _ R
  rw [read_back (M:=matrix (next z i) 2) (fun j=>col_sum (next z i ∘ put j) 2)
    (G.lines R E)] at K
  exact K (G.rows 2).1 (fun _ _ I=>rays_bound G.good G.color I (neg_ne_zero.mpr R))
    (fun _=>G.no_six)

theorem Clan.neighbor (G:Clan z f A B i l x) (R:r≠0) (N:h≠i) (E:B-A=r*(h-i))
    (L:lower (matrix (next z i) 2) r n):3*n≤groupSize 3 3 (f ∘ put h) A:=by
  obtain ⟨j,u,J,U⟩:=L
  unfold matrix at J
  obtain ⟨v,V⟩:=card_pos.mp J
  obtain ⟨Y,C⟩:=mem_filter.mp V
  have D:=mem_range.mp Y
  have K:=U.trans (cross_two (i:=j) G.color D C r)
  have P:=anchor_count G.node.tint (i:=i) (put_lt j D) (G.all _ (put_lt j D)) N E
  have W:=load_any (d:=3) G.node.good.free (put_lt i (put_lt j D)) R
  rw [load_step G.node.good.lip,load_step G.good.lip] at W
  have :=(G.node.binary.down h).total G.node.ne
  norm_num at W this
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
