import TorusFiveArborBranchRayMatrixJoin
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

theorem trio_push (H:Lip 3 z)
    (P:PartialPrefix 3 2 (d+1) z f A)
    (Q:∀r:F,r≠0 → ∀x<3^2,f x=A → load 2 d r z x<3) (o:F):
    PartialPrefix 3 1 (d+1) (child z o) (f ∘ put o) A:=by
  intro u U C v V E
  by_cases K:v=u
  · rw [K,sub_self];exact dvd_zero _
  have J:Exact 3 0 ((v:ℤ)-u):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
    intro Z
    have :=congrArg ZMod.val Z
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using U:u<3),
      Nat.mod_eq_of_lt (by simpa using V:v<3)] at this
    exact K this.symm
  have P₁:=P _ (put_lt o U) C _ (put_lt o V) E
  rw [dy H,pow_succ'] at P₁
  have L:=(mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp P₁
  by_contra N
  rw [show d+1=0+1+d by omega] at N
  rw [←zero_add d] at L
  obtain ⟨r,R,W⟩:=Pure.sign J L N
  have K₁:=point_cost (by decide:0<1) V J W
  have K₂:=Q r R _ (put_lt o U) C
  rw [load_step H] at K₂
  norm_num at K₁
  omega

theorem Clan.third (G:Clan z f A B i l x) (Q:num z i h U₀=6) (o:F):
    PartialPrefix 3 1 4 (child (base z i h) o) (lowerg z i h ∘ put o) U₀:=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  apply trio_push (G.good.restrict h).lip (G.agreed h U₀) _ o
  intro ρ V u U C
  have I:=G.budget_sign R E U C
  have F₁:=I.2 (by omega)
  unfold base at I F₁
  rcases (show ∀r ρ:F,r≠0 → ρ≠0 → ρ=r ∨ ρ= -r by decide) r ρ R V with rfl|rfl <;> omega

theorem Clan.two (G:Clan z f A B i l x) (Q:num z i h U₀=6) (o:F):
    groupSize 3 1 (lowerg z i h ∘ put o) U₀=2:=by
  have K (s:F):groupSize 3 1 (lowerg z i h ∘ put s) U₀≤2:=(G.rows h).2.1 s U₀
  change groupSize 3 2 (lowerg z i h) U₀=6 at Q
  rw [row_sum (i:=o) 1 _ _ (by decide:(0:F)≠1)] at Q
  have :=K o;have :=K (o+1);have :=K (o-1);omega

theorem Clan.six (G:Clan z f A B i l x) (Q:num z i h U₀=6):
    PartialPrefix 3 2 5 (base z i h) (lowerg z i h) U₀:=by
  apply cohere (focus (G.shield U₀) G.good.lip h) (G.good.restrict h).lip
    (G.third Q) (G.agreed h U₀) _ (by decide) (by decide)
  intro j k
  change 3^1<groupSize 3 1 (lowerg z i h ∘ put j) U₀+groupSize 3 1 (lowerg z i h ∘ put k) U₀
  rw [G.two Q,G.two Q]
  decide

theorem Clan.fourth (G:Clan z f A B i l x) (Q:num z i h U₀=6) (o:F):
    PartialPrefix 3 1 5 (child (base z i h) o) (lowerg z i h ∘ put o) U₀:=by
  apply trio_push (G.good.restrict h).lip (G.six Q) _ o
  intro r R u U _
  have Y:=put_lt h U
  have V:=G.node.margin 4 (by decide) (by decide) r R _ (put_lt i Y) (G.all _ Y)
  rw [load_step G.node.good.lip,load_step G.good.lip] at V
  norm_num at V
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
