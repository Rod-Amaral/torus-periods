import TorusFiveArborBranchRayThicketGain
namespace Torus.Pencil.Arbor.Depth.BranchRay.Thicket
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern


theorem combined (G:Quorum.Pack a f A 1 N) (P:Quorum.Pack a f A 0 M):
    N+M≤groupSize 3 (a+1) f A:=by
  obtain ⟨U,rfl,X,E⟩:=G
  obtain ⟨V,rfl,Y,L⟩:=P
  have K (x:ℕ) (Q:x∈U):∃y:ℕ,y<3^(a+1) ∧ f y=A ∧ y∉V ∧ (3:ℤ)^a∣(y:ℤ)-x:=by
    obtain ⟨X₁,C,W⟩:=X _ Q
    by_cases D:x∈V
    · obtain ⟨y,Y₁,F₁,R,H⟩:=W rfl
      exact ⟨_,Y₁,F₁,fun B₁=>R (L _ D _ B₁ H),H⟩
    exact ⟨_,X₁,C,D,by simp⟩
  choose! g T using K
  have J:Set.InjOn g (↑U):=by
    intro x Q y P₀ O
    have B₁:=(T _ P₀).2.2.2
    rw [←O] at B₁
    exact E y P₀ x Q (by simpa only [sub_sub_sub_cancel_left] using dvd_sub B₁ (T _ Q).2.2.2)
  have D:Disjoint (U.image g) V:=by
    apply disjoint_left.mpr
    intro w W
    obtain ⟨x,Q,rfl⟩:=mem_image.mp W
    exact (T x Q).2.2.1
  rw [←card_image_of_injOn J,←card_union_of_disjoint D]
  apply card_le_card
  intro w W
  rcases mem_union.mp W with W|W
  · obtain ⟨x,Q,rfl⟩:=mem_image.mp W
    exact mem_filter.mpr ⟨mem_range.mpr (T _ Q).1,(T _ Q).2.1⟩
  exact mem_filter.mpr ⟨mem_range.mpr (Y _ W).1,(Y _ W).2.1⟩

theorem win_unique {P:Quorum.Poll} (G:Quorum.Model a f D₀) (Q:Quorum.Model a f P) (A:F):
    D₀.win A=P.win A:=by
  have :=combined (G.win A) (Q.seen A)
  have :=combined (Q.win A) (G.seen A)
  have :=G.count A
  have :=Q.count A
  omega

theorem win_model (R:Rows a z f L) (H:Feasible 3 (a+2) n z)
    (T:Tint 3 (a+2) (a+1) z f) (G:Quorum.Model (a+1) f D₀) (A:F):
    D₀.win A=∑i:F,(L i).win A:=
  win_unique G (Quorum.Model.join (fun i=>(R i).model) (R.limits H T).rules) A

end Torus.Pencil.Arbor.Depth.BranchRay.Thicket
