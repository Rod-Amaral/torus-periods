import TorusFiveArborBranchRayMatrixProjection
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

def digit (k:ℕ) (u:F):ℕ:=
  if u=0 then k/100 else if u=1 then k/10%10 else k%10

def readrow (a b:ℕ) (r j u:F):ℕ:=
  if j=0 then digit a u else if j=1 then digit b u else
  9-(digit a (u+r)+digit b (u-r))

theorem digit_label (M:F→ℕ) (Q:M 0+M 1+M 2=9) (j:F):digit (label M) j=M j:=by
  have K:(100*M 0+10*M 1+M 2)/10=10*M 0+M 1:=by omega
  rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl <;>
    simp [label,digit,K,show (2:F)≠0 by decide,show (2:F)≠1 by decide] <;> omega

theorem read_back (K:∀i:F,M i 0+M i 1+M i 2=9)
    (Q:∀u:F,diagonal M u r=9):
    readrow (label (M 0)) (label (M 1)) r=M:=by
  funext j u
  rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl
  · simp [readrow,digit_label _ (K 0)]
  · simp [readrow,digit_label _ (K 1)]
  simp [readrow,show (2:F)≠0 by decide,show (2:F)≠1 by decide,
    digit_label _ (K 0),digit_label _ (K 1)]
  have Z:=Q (u+r)
  unfold diagonal at Z
  rw [add_sub_cancel_right,
    show u+r+r=u-r from (show ∀u r:F,u+r+r=u-r by decide) u r] at Z
  omega

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem table : ∀a∈labels,∀b∈labels,∀r:F,r≠0 →
    let M:=readrow a b r
    label (M 2)∈labels →
    (∀j u:F,0<M j u → rays M j u (-r)≤9) →
    (∀j u:F,2≤M j u → 9≤M j u + rays M j u (-r)) ∧
    ((∀j u:F,M j u=M 0 u) ∨ (∀u:F,sumcol M u=9) ∨
      ∃u:F,sumcol M u=11 ∧ ∀v:F,v≠u → sumcol M v=8):=by decide +kernel

theorem Clan.table (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)):
    let M:=matrix (next z i) 2
    (∀j u:F,2≤M j u → 9≤M j u + rays M j u (-r)) ∧
    ((∀j u:F,M j u=M 0 u) ∨ (∀u:F,sumcol M u=9) ∨
      ∃u:F,sumcol M u=11 ∧ ∀v:F,v≠u → sumcol M v=8):=by
  have K:=Matrix.table _ (G.rows 0).1 _ (G.rows 1).1 _ R
  rw [read_back (M:=matrix (next z i) 2) (fun j=>col_sum (next z i ∘ put j) 2)
    (G.lines R E)] at K
  exact K (G.rows 2).1 fun _ _ I=>rays_bound G.good G.color I (neg_ne_zero.mpr R)
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
