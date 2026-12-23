import TorusFiveArborBranchRayRimBond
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

def rate (m:ℕ) (z:ℕ→ℤ) (i h:F) (x:ℕ):ℕ:=
  ((range (3^m)).filter fun y=>(3:ℤ)^5∣z (put h y)-z (put i x)).card

theorem pay (H:Lip 3 z) (X:x<3^m) (i:F) (N:h≠i) (L:o≠i) (J:h≠o):
    3*need m 2 5 (child z i) x + rate m z i h x + rate m z i o x ≤
      need (m+1) 2 5 z (put i x):=by
  let c:ℕ→F:=fun y=>if (3:ℤ)^5∣z y-z (put i x) then 1 else 0
  have K (u:ℕ):c u=1 ↔ (3:ℤ)^5∣z u-z (put i x):=by simp [c]
  have C:PartialPrefix 3 (m+1) 5 z c 1:=by
    intro u _ U v _ V
    have :=dvd_sub ((K v).mp V) ((K u).mp U)
    rwa [sub_sub_sub_cancel_right] at this
  have T:=price_step H C (i:=i) X ((K _).mpr (by simp)) 2
  rw [sizes] at T
  have U (j:F):rate m z i j x=groupSize 3 m (c ∘ put j) 1:=by
    unfold rate groupSize
    congr 1
    apply filter_congr
    intro y _
    exact (K _).symm
  let g:F→ℕ:=fun j=>groupSize 3 m (c ∘ put j) 1
  have V:∑j:F,g j=g i+g h+g o:=(sum3 g).trans (all_orders g _ _ _ N L J).symm
  change (∑j:F,g j)+_≤g i+_ at T
  rw [V] at T
  rw [U,U]
  unfold g at T
  omega

theorem five_pay (G:Clan z f A B i l x) (D:Rows54 (Matrix.next z i) U₀ V E₀) (h:F):
    ∃y<3^2,lowerg z i h y=U₀ ∧ 5≤need 2 2 5 (base z i h) y:=by
  let a:=E₀ h+1
  let b:=E₀ h-1
  have K:num z i h U₀=5:=D.five h
  have P:groupSize 3 1 (lowerg z i h ∘ put a) U₀=2:=D.pairs h a (by simp [a])
  have Q:groupSize 3 1 (lowerg z i h ∘ put b) U₀=2:=D.pairs h b (by simp [b])
  obtain ⟨y,Y,C,F₁⟩:=first_bill ((G.good.restrict h).restrict a).lip (fourth G K a) P
  have H:=G.good.restrict h
  have T:2≤rate 1 (base z i h) a b y:=by
    rw [←Q]
    apply card_le_card
    intro u U
    obtain ⟨W,L⟩:=mem_filter.mp U
    refine mem_filter.mpr ⟨W,?_⟩
    apply bond (focus (G.shield U₀) G.good.lip h) H.lip (third G K) (G.agreed h U₀) _
      (by decide) (by decide) Y (mem_range.mp W) C L
    unfold lowerg at P Q
    rw [P,Q];decide
  have J:b≠a:=(show ∀h:F,h-1≠h+1 by decide) _
  have E:=pay H.lip Y a J (by simp [a]:E₀ h≠a) (by simp [b])
  refine ⟨_,put_lt a Y,C,?_⟩
  unfold base at T ⊢
  norm_num only [Nat.reduceAdd] at E
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Rim
