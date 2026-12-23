import TorusFiveArborBranchRayTilePath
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

def Slot (z:ℕ→ℤ) (i:F) (q y w:ℕ) (h k:F):Prop:=
  fits 3 2 3 q ((h.val:ℤ)+3^1*k.val-y) (child z i w-child z i y)

theorem locate (G:Clan z f A B i l x) (Y:y<3^3) (W:w<3^3)
    (Q:(q:F)≠0)
    (M:Matrix.next z i w-Matrix.next z i y=(q:F)*(h-y)):
    ∃k:F,Slot z i q y w h k:=by
  have K:fits 3 1 3 q ((h.val:ℤ)-y) (child z i w-child z i y):=by
    rw [fits,mul_assoc]
    apply (G.color _ Y _ W).trans
    rw [show 1+3=3+1 by decide,pow_succ]
    apply Int.ModEq.mul_left'
    rw [←ZMod.intCast_eq_intCast_iff]
    simpa using M
  obtain ⟨k,P⟩:=liftSlot Q K
  exact ⟨k,by rw [Slot,add_sub_right_comm];exact P⟩

theorem lands (G:Clan z f A B i l x) (W:w<3^3) (J:(w:F)=h) (C:Matrix.next z i w=g₀)
    (P:Slot z i q y w h k₀)
    (Z:u∈part (Matrix.next z i) h k₀ g₀):
    fits 3 2 3 q ((u:ℤ)-y) (child z i u-child z i y):=by
  obtain ⟨D,E,v,V,rfl⟩:=part_info Z
  have N:=(agree G W D (by rw [J,put_cast]) (C.trans E.symm))
  have L:Int.ModEq 243 (child z i (put h (put k₀ v))-child z i y)
      (child z i w-child z i y):=by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right]
    exact N
  apply L.trans
  apply Int.ModEq.trans P
  rw [Int.modEq_iff_dvd,←mul_sub,show (put h (put k₀ v):ℤ)-y-(h.val+3^1*(k₀.val:ℤ)-y)=3^2*v by
    simp only [put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring,
    mul_assoc,mul_left_comm (q:ℤ),←mul_assoc]
  exact dvd_mul_right _ _

theorem self_slot (Z:y∈part g h k₀ g₀) (z:ℕ→ℤ) (i:F) (q:ℕ):
    Slot z i q y y h k₀:=by
  obtain ⟨_,_,u,_,rfl⟩:=part_info Z
  rw [Slot,fits,sub_self,Int.modEq_iff_dvd,sub_zero,
    show (h.val:ℤ)+3^1*k₀.val-put h (put k₀ u)=3^2*(-(u:ℤ)) by
      simp only [put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring,
    mul_assoc,mul_left_comm (q:ℤ),←mul_assoc]
  exact dvd_mul_right _ _
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
