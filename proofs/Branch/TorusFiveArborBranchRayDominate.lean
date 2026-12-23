import TorusFiveArborBranchRayMargin
namespace Torus.Pencil.Arbor.Depth.BranchRay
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

theorem Margin.dominate (M:Margin m R z f A) (H:Lip 3 z)
    (T:Tint 3 (m+1) m z f) (J:m<6)
    (Z:PartialPrefix 3 m 6 (child z l) (f ∘ put l) A)
    (Q:R≤groupSize 3 m (f ∘ put l) A) (P:0<R):
    PartialPrefix 3 (m+1) 6 z f A:=by
  obtain ⟨y,Y⟩:=card_pos.mp (P.trans_le Q)
  obtain ⟨U,B₁⟩:=mem_filter.mp Y
  have B₂:=mem_range.mp U
  suffices K:∀d:ℕ,m<d→d≤6→PartialPrefix 3 (m+1) d z f A from K 6 J le_rfl
  intro d L
  induction d,L using Nat.le_induction with
  | base=>exact fun _=>agree_digit T A
  | succ d L ih=>
    intro W x X C v V E
    have B₃ (x:ℕ) (X:x<3^(m+1)) (C:f x=A):(3:ℤ)^(d+1)∣z (put l y)-z x:=by
      obtain ⟨i,u,U₁,rfl⟩:=breakdown X
      by_cases O:l=i
      · subst i
        rw [dy H,pow_succ']
        exact mul_dvd_mul_left _ ((pow_dvd_pow _ (show d≤6 by omega)).trans (Z _ U₁ C _ B₂ B₁))
      by_contra D₁
      obtain ⟨r,R₁,F₁⟩:=slope (ih (by omega)) O U₁ B₂ C B₁ D₁
      have K₁:=Halves.mass_cost O U₁ B₂ B₁ Z (by omega) F₁ H
      exact (M d L W r R₁ _ X C).not_ge (Q.trans K₁)
    have D₁:=dvd_sub (B₃ _ X C) (B₃ _ V E)
    rwa [sub_sub_sub_cancel_left] at D₁

theorem Grid.row_margin (G:Grid 5 14 z f A B)
    (V:∀i l:F,weight 4 f A i l<3*q) (i:F):
    Margin 4 (3*q) (child z i) (f ∘ put i) A:=by
  have M:Margin 5 (3*(3*q)) z f A:=by intro d J W;omega
  apply M.down G le_rfl _ i
  intro l
  rw [sizes,sum3]
  have :=V l 0
  have :=V l 1
  have :=V l 2
  unfold weight at *
  omega

theorem Grid.cell_margin (G:Grid 5 14 z f A B)
    (V:∀i l:F,weight 4 f A i l<3*q) (i l:F):
    Margin 3 q (child (child z i) l) ((f ∘ put i) ∘ put l) A:=
  (G.row_margin V i).down (G.down i) le_rfl (V i) l
end Torus.Pencil.Arbor.Depth.BranchRay
