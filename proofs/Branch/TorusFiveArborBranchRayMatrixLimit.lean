import TorusFiveArborBranchRayMatrixTable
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

def base (z:ℕ→ℤ) (i h:F):ℕ→ℤ:=child (child z i) h
def lowerg (z:ℕ→ℤ) (i h:F):ℕ→F:=next z i ∘ put h
def num (z:ℕ→ℤ) (i h u:F):ℕ:=matrix (next z i) 2 h u

theorem ray_total (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)) (h u:F):
    num z i h u+rays (matrix (next z i) 2) h u r=9:=by
  let M:=matrix (next z i) 2
  have K:=G.lines R E
  change M h u+rays M h u r=9
  change ∀u:F,diagonal M u r=9 at K
  unfold diagonal at K
  unfold rays
  have P:∀v w:F,v+w+w=v-w:=by decide
  have Q:∀v w:F,v-w-w=v+w:=by decide
  rcases Torus.Pencil.Trio.cases3 h with rfl|rfl|rfl
  · rw [zero_add,show (0:F)-1=2 by decide,←add_assoc];exact K u
  · rw [sub_self,show (1:F)+1=2 by decide]
    have :=K (u-r)
    rw [sub_add_cancel,Q] at this
    omega
  rw [show (2:F)+1=0 by decide,show (2:F)-1=1 by decide]
  have :=K (u+r)
  rw [P,add_sub_cancel_right] at this
  omega

theorem Clan.budget_sign (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (Y:y<3^2) (C:lowerg z i h y=U₀):
    3*load 2 3 r (base z i h) y<num z i h U₀ ∧
    (2≤num z i h U₀ → 3*load 2 3 (-r) (base z i h) y≤num z i h U₀):=by
  have X:=put_lt h Y
  have D:rays (matrix (next z i) 2) h U₀ r ≤ cross 2 3 r (child z i) h y:=
    cross_two G.color Y C r
  have T:=ray_total G R E h U₀
  have L:=G.node.tint.count (i:=i) X (G.all _ X) G.ne
    (show B-A=r*(l-i) by linear_combination -E)
  have H:0<groupSize 3 3 (f ∘ put l) B:=card_pos.mpr
    ⟨x,mem_filter.mpr ⟨mem_range.mpr G.ext,G.opp⟩⟩
  have W:mass 3 3 3 z i (put h y) r l≤cross 3 3 r z i (put h y):=
    single_le_sum (f:=mass 3 3 3 z i (put h y) r) (fun _ _=>Nat.zero_le _) (mem_univ l)
  have J:=load_any (d:=3) G.node.good.free (put_lt i X) R
  rw [load_step G.node.good.lip,load_step G.good.lip] at J
  unfold base
  constructor
  · norm_num at J;omega
  intro V
  have D₁:rays (matrix (next z i) 2) h U₀ (-r) ≤ cross 2 3 (-r) (child z i) h y:=
    cross_two G.color Y C (-r)
  have L₁:9≤num z i h U₀+rays (matrix (next z i) 2) h U₀ (-r):=(G.table R E).1 _ _ V
  have J₁:=load_any (d:=3) G.good.free X (neg_ne_zero.mpr R)
  rw [load_step G.good.lip] at J₁
  norm_num at J₁
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
