import TorusFiveArborBranchRayRimFixed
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

def plate (z:ℕ→ℤ) (f:ℕ→F) (A h j u:F):Finset ℕ:=
  (patch (child z h) (f ∘ put h) A j u).image (put h)

theorem plate_size (z:ℕ→ℤ) (f:ℕ→F) (A h j u:F):
    (plate z f A h j u).card=amt (child z h) (f ∘ put h) A j u:=by
  rw [plate,card_image_of_injective _ (put_injective h),patch_size]
  rfl

theorem plate_info (X:x∈plate z f A h o V):
    x<3^4 ∧ f x=A ∧ tint 3 4 z x=V ∧ (x:F)=h ∧
      ∃u∈bunch (child z h) (f ∘ put h) A o V,x=put h (put o u):=by
  obtain ⟨y,Y,rfl⟩:=mem_image.mp X
  obtain ⟨U,P,Q,_⟩:=patch_visible Y
  rw [tint_child] at Q
  obtain ⟨u,T,rfl⟩:=mem_image.mp Y
  exact ⟨put_lt h U,P,Q,put_cast _ _,u,T,rfl⟩

theorem plate_sep (z:ℕ→ℤ) (f:ℕ→F) (A j k u v:F) (N:h≠i):
    Disjoint (plate z f A h j u) (plate z f A i k v):=by
  apply disjoint_left.mpr
  intro _ X Y
  exact N ((plate_info X).2.2.2.1.symm.trans (plate_info Y).2.2.2.1)

theorem plate_count (G:Clan z f A B i l x) (h u:F):
    (plate z f A i h u).card=num z i h u:=by
  rw [plate_size,amt_size _ (show Solid 3 2 ((f ∘ put i) ∘ put h) A from
    fun y Y=>G.all _ (put_lt h Y))]
  unfold num matrix Matrix.next groupSize
  simp only [Function.comp_apply,tint_child,Nat.reduceAdd]

theorem plate_x (Y:y∈plate z f A h o V):
    (3:ℤ)^2∣(y:ℤ)-pivot (fun _=>o) h:=by
  obtain ⟨u,_,rfl⟩:=(plate_info Y).2.2.2.2
  exact ⟨u,by simp only [put,pivot,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring⟩

theorem plate_z (G:Clan z f A B i l x) (D:Rows54 (Matrix.next z i) U₀ V E₀)
    (Y:y∈plate z f A i h U₀) (W:w∈plate z f A i o U₀):
    (3:ℤ)^6∣z w-z y:=by
  obtain ⟨v,K,rfl⟩:=mem_image.mp Y
  obtain ⟨u,T,rfl⟩:=mem_image.mp W
  obtain ⟨P,_,Q,_⟩:=patch_visible K
  obtain ⟨M,_,L,_⟩:=patch_visible T
  rw [tint_child] at Q L
  rw [dy G.node.good.lip,pow_succ']
  exact mul_dvd_mul_left _ (G.whole (U₀:=U₀) (fun j=>(D.five j).ge) _ P Q _ M L)
end Torus.Pencil.Arbor.Depth.BranchRay.Rim
