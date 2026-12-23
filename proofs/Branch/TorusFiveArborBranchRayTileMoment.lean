import TorusFiveArborBranchRayTileRep
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tile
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

variable {v₂:F→F→ℕ}

theorem connect (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (D:Rows (Matrix.next z i) a₁ a₂ E₀)
    (J:Function.Injective (fun j:F=>a₂ j-r*j))
    (W:∀j u:F,At (Matrix.next z i) j u (v₂ j u))
    (T:Walk z i l x q (v₂ 0 α)) (h:F):
    Along z i q E₀ h 0 (v₂ h (α+r*h)) (v₂ 0 α):=by
  obtain ⟨j,L⟩:=onto G R E D α
  have U:Walk z i l x q (v₂ 0 (α+r*0)):=by simpa using T
  have P:=one_along G R E D J L (v₂:=fun j=>v₂ j (α+r*j)) (fun k=>W _ _) U
  have K:=Int.ModEq.sub (P 0) (P h)
  rw [sub_sub_sub_cancel_left,←mul_sub,sub_sub_sub_cancel_left,mul_zero,add_zero] at K
  exact K

theorem three_int (g:F→ℤ):∑i:F,g i=g 0+g 1+g 2:=by
  rw [show (univ:Finset (ZMod 3))={0,1,2} by decide]
  simp only [sum_insert (by decide:(0:F)∉({1,2}:Finset (ZMod 3))),
    sum_insert (by decide:(1:F)∉({2}:Finset (ZMod 3))),sum_singleton,add_assoc]

theorem sum_mod {a b:F→ℤ} (P:∀u:F,Int.ModEq 243 (a u) (b u)):
    Int.ModEq 243 (∑j:F,a j) (∑j:F,b j):=by
  rw [three_int,three_int]
  exact ((P 0).add (P 1)).add (P 2)

theorem slope_sum {p:F→ℕ} (R:∀u:F,(p u:F)=r)
    (K:∀u v:F,u≠v → ¬(3:ℤ)^2∣(p v:ℤ)-p u):
    Int.ModEq 9 (∑u:F,(p u:ℤ)) (3*r.val):=by
  have Y (u:F):(3:ℤ)∣(p u:ℤ)-r.val:=by
    rw [←show (↑(3:ℕ):ℤ)=3 by rfl,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simp [R]
  choose t D using Y
  have H (u v:F) (N:u≠v):((t u):F)≠((t v):F):=by
    intro W
    have I:=(ZMod.intCast_eq_intCast_iff _ _ 3).mp W
    apply K u v N
    rw [show (p v:ℤ)-p u=3*(t v-t u) by have:=D u;have:=D v;omega,pow_two]
    exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp I)
  have L:= (show ∀a b c:F,a≠b → b≠c → c≠a → a+b+c=0 by decide) _ _ _
    (H 0 1 (by decide)) (H 1 2 (by decide)) (H 2 0 (by decide))
  have U:(3:ℤ)∣t 0+t 1+t 2:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by simpa using L)
  rw [three_int,Int.modEq_iff_dvd]
  have:=D 0;have:=D 1;have:=D 2
  obtain ⟨k,B⟩:=U
  exact ⟨-k,by omega⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
