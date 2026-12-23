import TorusFiveArborBranchRayRimPlate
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

def Outside (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀r:F,r≠0 → ∀x<3^4,f x=A → ∃q:ℕ,(q:F)=r ∧ Bound 3 4 4 q 2 z x

def Closed (z:ℕ→ℤ) (f:ℕ→F) (A h o u:F):Prop:=
  ∀y∈plate z f A h o u,∀w∈plate z f A h o u,(3:ℤ)^6∣z w-z y

theorem close (G:Clan z f A B i l x) (R:r≠0) (L:Facing (child z h) (f ∘ put h) A r)
    (S:Solid 3 2 ((f ∘ put h) ∘ put o) A) (D:Shape (child z h) o U₀ V E₀) (N:U₀≠V):
    Closed z f A h o U₀:=by
  intro y Y w W
  obtain ⟨v,K,rfl⟩:=(plate_info Y).2.2.2.2
  obtain ⟨u,T,rfl⟩:=(plate_info W).2.2.2.2
  rw [dy G.node.good.lip,pow_succ']
  exact mul_dvd_mul_left _ (covered (weak_node G.node h) R L S D N K T)

theorem inside (C:Closed z f A h o U₀) (Y:y∈plate z f A h o U₀) (W:w∈plate z f A h o U₀)
    (q:ℕ):fits 3 2 4 q ((w:ℤ)-y) (z w-z y):=by
  have K:=dvd_sub (plate_x W) (plate_x Y)
  rw [sub_sub_sub_cancel_right] at K
  rw [fits,Int.modEq_iff_dvd]
  apply dvd_sub _ (C y Y w W)
  rw [show (3:ℤ)^6=↑(3:ℕ)^4*(3:ℤ)^2 by decide,mul_assoc]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right K _)

theorem slide (G:Clan z f A B i l x)
    (Y:y∈plate z f A h o V) (W:w∈plate z f A i e U₀) (Q:(q:F)≠0)
    (M:U₀-V=(q:F)*(i-h)):
    ∃j:F,fits 3 2 4 q (pivot (fun _=>j) i-y) (z w-z y):=by
  obtain ⟨T,L,P,J,_⟩:=plate_info Y
  obtain ⟨B₁,H,K,_⟩:=plate_info W
  obtain ⟨a,E,D⟩:=tint_diff (p:=3) (m:=4) ((G.node.tint.diff T B₁).mp (L.trans H.symm))
  have V₁:a≡q*((i.val:ℤ)-y) [ZMOD (↑(3:ℕ):ℤ)]:=by
    rw [←ZMod.intCast_eq_intCast_iff]
    rw [D,K,P,M]
    simp [J]
  have F₁:fits 3 1 4 q ((i.val:ℤ)-y) (z w-z y):=by
    rw [fits,E,show 1+4=4+1 by decide,pow_succ,mul_assoc]
    exact V₁.mul_left'
  obtain ⟨j,F₂⟩:=liftSlot Q F₁
  exact ⟨j,by rw [pivot,add_sub_right_comm];exact F₂⟩

theorem sweep (G:Clan z f A B i l x) (D:Rows54 (Matrix.next z i) U₀ V E₀)
    (W:w∈plate z f A i e U₀)
    (Z:fits 3 2 4 q (pivot (fun _=>h) i-y) (z w-z y))
    (P:u∈plate z f A i h U₀):
    fits 3 2 4 q ((u:ℤ)-y) (z u-z y):=by
  have K:Int.ModEq 729 (z u-z y) (z w-z y):=by
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right]
    exact plate_z G D P W
  apply (K.trans Z).trans
  rw [Int.modEq_iff_dvd,←mul_sub,sub_sub_sub_cancel_right,show (729:ℤ)=↑(3:ℕ)^4*(3:ℤ)^2 by decide,mul_assoc]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (plate_x P) _)
end Torus.Pencil.Arbor.Depth.BranchRay.Rim
