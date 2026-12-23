import TorusFiveArborBranchRayRimFacing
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

theorem blocked (G:Mesh.Local z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (R:r≠0):
    load 1 2 r (child (child z i) h) o.val=0:=by
  have K:∀u v r:F,u≠v → r≠0→1≤count u v (u+r)+count u v (u-r):=by decide
  have H:=G.good.restrict i
  have L:=cross_two (Mesh.g_tint G S) (i:=h) (ZMod.val_lt o) F₁ r
  have W:=load_any (d:=2) H.free (put_lt h (ZMod.val_lt o)) R
  rw [load_step H.lip] at W
  rw [D.size,D.size] at L
  have :=K _ _ _ N R
  norm_num at W
  omega

theorem dim (G:Mesh.Local z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i h e=U₀):
    (3:ℤ)^5∣z (pos i h e)-z (pos i h o):=by
  by_cases L:e=o
  · rw [L,sub_self];exact dvd_zero _
  have K:Exact 3 0 ((e.val:ℤ)-o.val):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [eq_comm] using L
  have P:=Mesh.equal_g G (pos_lt i h o) (S _ (put_lt h o.val_lt))
    (pos_lt i h e) (S _ (put_lt h e.val_lt)) (F₂.trans F₁.symm)
  rw [pos,pos,dy G.good.lip,dy (Lip.sub G.good.lip i)] at P ⊢
  let Z:=child (child z i) h
  have P₁:(3:ℤ)^(0+2)∣Z e.val-Z o.val:=by
    change (3:ℤ)^4∣3*(3*(Z e.val-Z o.val)) at P
    norm_num at P ⊢
    omega
  by_contra J
  have Q:¬(3:ℤ)^(0+1+2)∣Z e.val-Z o.val:=by
    change ¬(3:ℤ)^5∣3*(3*(Z e.val-Z o.val)) at J
    norm_num at J ⊢
    omega
  obtain ⟨r,R,W⟩:=sign (d:=2) K P₁ Q
  have H:=point_cost (by decide:0<1) e.val_lt K W
  rw [show load 1 2 r Z o.val=0 from blocked G S D N F₁ R] at H
  exact (by decide:¬3^0≤0) H

theorem avoid (G:Mesh.Local z f A B) (L:Facing z f A r) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i l e=U₀)
    (N₁:l≠h) (M:matchAt 3 3 1 r ((pos i l e:ℤ)-pos i h o) (z (pos i l e)-z (pos i h o))):
    False:=by
  have K:=pos_exact N₁ i e o
  have U:=L _ (pos_lt i h o)
    (S _ (put_lt h o.val_lt)) _
    (union_subset (tuft_small i l (E₀ l)) (tuft_small i h (E₀ h))) (by
      intro w W
      rcases mem_union.mp W with W|W
      · obtain ⟨v,T,rfl⟩:=mem_image.mp W
        have E:dot z i l v=U₀:=by rw [D.value,ite_eq_right (mem_erase.mp T).1]
        exact pos_bonus (dim G S D N F₂ E) _ K.1 M
      obtain ⟨v,T,rfl⟩:=mem_image.mp W
      have E:dot z i h v=U₀:=by rw [D.value,ite_eq_right (mem_erase.mp T).1]
      exact pos_bonus (dim G S D N F₁ E) _ (by simp) (by simp [matchAt]))
  rw [card_union_of_disjoint (tuft_disjoint N₁ i _ _),tuft_size,tuft_size] at U
  exact (by decide:¬2+2≤3^(2+1-(1+1))) U
end Torus.Pencil.Arbor.Depth.BranchRay.Rim
