import TorusFiveArborBranchRayRimForce
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rim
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

theorem bond (M:Sector.Shield 3 (m+1) t D z f A) (H:Lip 3 z)
    (Z:∀l:F,PartialPrefix 3 m d (child z l) (f ∘ put l) A)
    (P:PartialPrefix 3 (m+1) d z f A)
    (G:3^m<groupSize 3 m (f ∘ put i) A+groupSize 3 m (f ∘ put l) A)
    (K:t<d) (V:d<D) (U:u<3^m) (W:w<3^m) (C:f (put i u)=A) (E:f (put l w)=A):
    (3:ℤ)^(d+1)∣z (put l w)-z (put i u):=by
  by_cases L:l=i
  · subst l
    rw [dy H,pow_succ']
    exact mul_dvd_mul_left _ (Z i _ U C _ W E)
  by_contra N
  obtain ⟨r,R,Q⟩:=Halves.slope P L U W C E N
  apply G.not_ge
  rw [←band_card,←band_card,←card_union_of_disjoint (band_sep L)]
  have I:=union_subset (band_subset (m:=m) (φ:=f) i A) (band_subset (φ:=f) l A)
  apply M d K V r R _ (put_lt i U) C 0 (Nat.zero_lt_succ _) _ I
  intro w T
  refine ⟨by simp,?_⟩
  rcases mem_union.mp T with T|T
  · exact band_slope H (Z i) le_rfl U C (by simp [matchAt]) _ T
  exact band_slope H (Z l) le_rfl W E Q _ T

theorem third (G:Clan z f A B i l x) (Q:num z i h U₀=5) (o:F):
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

theorem fourth (G:Clan z f A B i l x) (Q:num z i h U₀=5) (o:F):
    PartialPrefix 3 1 5 (child (base z i h) o) (lowerg z i h ∘ put o) U₀:=by
  intro u U C w W E
  by_cases N:w=u
  · rw [N,sub_self];exact dvd_zero _
  have J:Exact 3 0 ((w:ℤ)-u):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
    intro Z
    have :=congrArg ZMod.val Z
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using U:u<3),
      Nat.mod_eq_of_lt (by simpa using W:w<3)] at this
    exact N this.symm
  have P:=third G Q o _ U C _ W E
  by_contra Z
  obtain ⟨r,R,M⟩:=Pure.sign (d:=4) J P Z
  have F₁:=point_cost (by decide:0<1) W J M
  have Y:=put_lt h (put_lt o U)
  have V:=G.node.margin 4 (by decide) (by decide) r R _ (put_lt i Y) (G.all _ Y)
  rw [load_step G.node.good.lip,load_step G.good.lip,load_step (G.good.restrict h).lip] at V
  unfold base at F₁
  norm_num at F₁ V
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Rim
