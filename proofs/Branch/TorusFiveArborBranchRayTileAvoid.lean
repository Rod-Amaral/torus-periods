import TorusFiveArborBranchRayTileHit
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

theorem chosen (K:matrix (g ∘ put h) 1 k₀ g₀=2):∃y:ℕ,y∈part g h k₀ g₀:=by
  rw [←part_count] at K
  exact card_pos.mp (K ▸ (by decide:0<2))

theorem second (Y:y∈part g h k₀ g₀) (V:v∈part g h k₁ g₀)
    (D:(3:ℤ)^2∣(v:ℤ)-y):k₀=k₁:=by
  obtain ⟨_,_,a,_,rfl⟩:=part_info Y
  obtain ⟨_,_,b,_,rfl⟩:=part_info V
  change (↑(3:ℕ):ℤ)^2∣_ at D
  rw [dx,pow_succ',pow_one] at D
  have K:=(mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp D
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff] at K
  simpa only [Int.cast_natCast,put_cast] using K

theorem avoid_tall (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (N:h₀≠h₁) (L:g₁-g₀=r*(h₁-h₀))
    (D₀:Tall (Matrix.next z i) h₀ g₀) (D₁:Tall (Matrix.next z i) h₁ g₁):False:=by
  obtain ⟨e,H⟩:=D₀
  obtain ⟨o,I⟩:=D₁
  obtain ⟨w,W⟩:=chosen (I (o+1) (by simp))
  obtain ⟨y,Y⟩:=chosen (H (e+1) (by simp))
  obtain ⟨v,V⟩:=chosen (H (e-1) (by simp))
  have J (k:F) (K:k≠e) (u:ℕ) (U:u∈part (Matrix.next z i) h₀ k g₀):
      ∃q:ℕ,(q:F)≠0 ∧ Walk z i l x q u ∧ Slot z i q u w h₁ o:=by
    obtain ⟨q,Q,P,T⟩:=start G R E (part_info U).1
    have Q₁:(q:F)≠0:=by rwa [Q]
    obtain ⟨k',S⟩:=locate G (part_info U).1 (part_info W).1 Q₁ (h:=h₁)
      (by rw [Q,part_index U,(part_info U).2.1,(part_info W).2.1,L])
    refine ⟨q,Q₁,P,?_⟩
    by_cases M:k'=o
    · rwa [←M]
    have F₁:=small G N T U (part_info W).1 (part_index W) (part_info W).2.1 S
    unfold lowerg at F₁
    rw [H k K,I _ M] at F₁
    omega
  obtain ⟨q,Q,P,S⟩:=J _ (by simp) _ Y
  obtain ⟨q',_,P',S'⟩:=J _ (by simp) _ V
  have C:=(part_index Y).trans (part_index V).symm
  have B₁:=agree G (part_info Y).1 (part_info V).1 C
    ((part_info Y).2.1.trans (part_info V).2.1.symm)
  exact (show ∀a:F,a+1≠a-1 by decide) e (second Y V (centered G Q C B₁ P P' S S'))
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
