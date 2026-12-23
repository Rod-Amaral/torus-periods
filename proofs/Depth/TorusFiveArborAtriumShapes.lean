import TorusFiveArborAtriumSigns
namespace Torus.Pencil.Arbor.Depth.Atrium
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
open Torus.Pencil.Arbor.Depth.Bower
variable {C₀ C₁ : F}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.BranchRay
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {v₂:F→F→ℕ}

-- Adapted from TorusFiveArborBranchRayTileHit for a row with two exterior colors.
theorem tri_small (G:Pane z f A B i l x)
    (N:h₀≠h₁) (T:Bound 3 3 3 q 2 (child z i) y)
    (Z:y∈BranchRay.Tile.part (Matrix.next z i) h₀ k₀ g₀)
    (W:w<3^3) (J:(w:F)=h₁) (C:Matrix.next z i w=g₁)
    (P:BranchRay.Tile.Slot z i q y w h₁ k₁):
    matrix (lowerg z i h₀) 1 k₀ g₀+matrix (lowerg z i h₁) 1 k₁ g₁≤3:=by
  let g:=Matrix.next z i
  have K:BranchRay.Tile.part g h₀ k₀ g₀ ∪ BranchRay.Tile.part g h₁ k₁ g₁ ⊆ range (3^3):=by
    intro u U
    rcases mem_union.mp U with U|U <;> exact mem_range.mpr (BranchRay.Tile.part_info U).1
  unfold lowerg
  rw [←part_count,←part_count,←card_union_of_disjoint (part_disjoint g N _ _ _ _)]
  apply T 0 (by decide) _ K
  intro v V
  refine ⟨by simp,?_⟩
  rcases mem_union.mp V with V|V
  · exact tri_lands G (BranchRay.Tile.part_info Z).1 (BranchRay.Tile.part_index Z) (BranchRay.Tile.part_info Z).2.1 (self_slot Z z i q) V
  exact tri_lands G W J C P V

theorem tri_centered (G:Pane z f A B i l x) (Q:(q:F)≠0)
    (J:(y:F)=(v:F)) (C:(3:ℤ)^5∣child z i v-child z i y)
    (P:BranchRay.Tile.Walk z i l x q y) (T:BranchRay.Tile.Walk z i l x q' v)
    (F₁:BranchRay.Tile.Slot z i q y w h k₁) (F₂:BranchRay.Tile.Slot z i q' v w h k₁):
    (3:ℤ)^2∣(v:ℤ)-y:=by
  have E:=tri_same_slope G J C P T
  unfold BranchRay.Tile.Slot at F₁ F₂
  have L:=change_slope (j:=0) (s:=2) (by simp) F₁ E
  have M:Int.ModEq 243 (child z i w-child z i v) (child z i w-child z i y):=by
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_left]
    exact C
  have D:=Int.modEq_iff_dvd.mp ((Int.ModEq.symm F₂).trans (M.trans L))
  rw [←mul_sub,sub_sub_sub_cancel_left,show 2+3=3+2 by decide,pow_add,mul_assoc] at D
  have K:¬(↑(3:ℕ):ℤ)∣(q':ℤ):=by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd (q':ℤ) 3,Int.cast_natCast]
    have I:((q:ℤ):F)=((q':ℤ):F):=(ZMod.intCast_eq_intCast_iff _ _ 3).mpr
      (Int.modEq_iff_dvd.mpr (by rw [pow_succ'] at E;exact (dvd_mul_right _ _).trans E))
    simp only [Int.cast_natCast] at I
    exact I ▸ Q
  exact (Nat.prime_iff_prime_int.mp (prime 3)).pow_dvd_of_dvd_mul_left 2 K
    ((mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)^3≠0)).mp D)


-- Adapted from TorusFiveArborBranchRayTileAvoid for a row with two exterior colors.
theorem tri_avoid_tall (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (N:h₀≠h₁) (L:g₁-g₀=r*(h₁-h₀))
    (D₀:Tall (Matrix.next z i) h₀ g₀) (D₁:Tall (Matrix.next z i) h₁ g₁):False:=by
  obtain ⟨e,H⟩:=D₀
  obtain ⟨o,I⟩:=D₁
  obtain ⟨w,W⟩:=BranchRay.Tile.chosen (I (o+1) (by simp))
  obtain ⟨y,Y⟩:=BranchRay.Tile.chosen (H (e+1) (by simp))
  obtain ⟨v,V⟩:=BranchRay.Tile.chosen (H (e-1) (by simp))
  have J (k:F) (K:k≠e) (u:ℕ) (U:u∈BranchRay.Tile.part (Matrix.next z i) h₀ k g₀):
      ∃q:ℕ,(q:F)≠0 ∧ BranchRay.Tile.Walk z i l x q u ∧ BranchRay.Tile.Slot z i q u w h₁ o:=by
    obtain ⟨q,Q,P,T⟩:=tri_start G R E (BranchRay.Tile.part_info U).1
    have Q₁:(q:F)≠0:=by rwa [Q]
    obtain ⟨k',S⟩:=tri_locate G (BranchRay.Tile.part_info U).1 (BranchRay.Tile.part_info W).1 Q₁ (h:=h₁)
      (by rw [Q,BranchRay.Tile.part_index U,(BranchRay.Tile.part_info U).2.1,(BranchRay.Tile.part_info W).2.1,L])
    refine ⟨q,Q₁,P,?_⟩
    by_cases M:k'=o
    · rwa [←M]
    have F₁:=tri_small G N T U (BranchRay.Tile.part_info W).1 (BranchRay.Tile.part_index W) (BranchRay.Tile.part_info W).2.1 S
    unfold lowerg at F₁
    rw [H k K,I _ M] at F₁
    omega
  obtain ⟨q,Q,P,S⟩:=J _ (by simp) _ Y
  obtain ⟨q',_,P',S'⟩:=J _ (by simp) _ V
  have C:=(BranchRay.Tile.part_index Y).trans (BranchRay.Tile.part_index V).symm
  have B₁:=tri_agree G (BranchRay.Tile.part_info Y).1 (BranchRay.Tile.part_info V).1 C
    ((BranchRay.Tile.part_info Y).2.1.trans (BranchRay.Tile.part_info V).2.1.symm)
  exact (show ∀a:F,a+1≠a-1 by decide) e (second Y V (tri_centered G Q C B₁ P P' S S'))


-- Adapted from TorusFiveArborBranchRayTileNarrow for a row with two exterior colors.
theorem tri_regular (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)):
    ¬unequal (matrix (Matrix.next z i) 2) r:=by
  rintro ⟨h,u,M⟩
  obtain ⟨v,V,D⟩:=(tri_tall G h).2 u (by rw [M,ite_eq_left rfl,ite_eq_left rfl])
  let j:=h+(u-v)/r
  have K:j≠h:=by simp [j,div_ne_zero (sub_ne_zero.mpr V.symm) R]
  have F₁:matrix (Matrix.next z i) 2 j u=5:=by rw [M,ite_eq_right K,ite_eq_left rfl]
  have L:u-v=r*(j-h):=by simp only [j,add_sub_cancel_left,mul_div_cancel₀ _ R]
  exact tri_avoid_tall G R E K.symm L D ((tri_tall G j).1 u F₁)

theorem tri_three_cases (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)):
    let M:=matrix (Matrix.next z i) 2
    (uniform54 M ∧ BranchRay.Matrix.lower M r 5 ∧ BranchRay.Matrix.lower M (-r) 5) ∨
      (cyclic441 M 0 ∧ BranchRay.Matrix.lower M r 8 ∧ BranchRay.Matrix.lower M (-r) 8) ∨
      (cyclic441 M r ∧ BranchRay.Matrix.lower M r 8 ∧ BranchRay.Matrix.lower M (-r) 8):=by
  rcases G.profile R E with H|H|H|⟨H,_⟩
  · exact Or.inl H
  · exact Or.inr (Or.inl H)
  · exact Or.inr (Or.inr H)
  exact (tri_regular G R E H).elim

end Torus.Pencil.Arbor.Depth.Atrium
