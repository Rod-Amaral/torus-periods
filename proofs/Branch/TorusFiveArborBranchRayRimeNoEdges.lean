import TorusFiveArborBranchRayRimeThin
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rime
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
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice

theorem no_link (H:Lip 3 z)
    (Q:PartialPrefix 3 2 3 (child z l) (f ∘ put l) B) (M:matrix f 2 l B=3)
    (I:i≠l) (X:x<3^2) (Y:y<3^2) (C:f (put l y)=B)
    (K:load 3 3 r z (put i x)≤1):
    wt 3 3 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x))=0:=by
  have E:Exact 3 0 ((put l y:ℤ)-put i x):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
      put_cast,put_cast]
    exact I
  rw [wt_exact _ _ (by decide:0<3) E]
  apply ite_eq_right
  intro V
  have U:=Halves.mass_cost I.symm X Y C Q le_rfl V H
  unfold matrix at M
  norm_num only [Nat.reduceAdd] at U
  omega

theorem no_self (H:Lip 3 z) (Y:y<3^2) (K:load 3 3 r z (put i x)≤1):
    wt 3 3 r ((put i y:ℤ)-put i x) (z (put i y)-z (put i x))=0:=by
  rw [dx,dy H,wt_step]
  rw [load_step H] at K
  have U:wt 2 3 r ((y:ℤ)-x) (child z i y-child z i x)≤load 2 3 r (child z i) x:=
    single_le_sum (f:=fun y:ℕ=>wt 2 3 r ((y:ℤ)-x) (child z i y-child z i x))
      (fun _ _=>Nat.zero_le _) (mem_range.mpr Y)
  omega

theorem no_edges (G:Deviant z f A n) (O:A≠B)
    (L:∀w<3^3,f w=B→load 3 3 r z w≤1)
    (X:x<3^3) (C:f x=B) (Y:y<3^3) (D:f y=B):
    wt 3 3 r ((y:ℤ)-x) (z y-z x)=0:=by
  obtain ⟨i,W⟩:=G.missing
  obtain ⟨e,Z,U⟩:=Torus.Pencil.Trio.other O
  obtain ⟨l,h,I,J,K,V,F₁,F₂⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h ∧
      matrix f 2 l B=3 ∧ matrix f 2 h e=3 ∧ matrix f 2 h B=0:=by
    let l:=i+1
    let h:=i-1
    have I:i≠l:=by simp [l]
    have J:i≠h:=Ne.symm (by simp [h])
    have K:l≠h:=(show ∀i:F,i+1≠i-1 by decide) i
    rcases G.openTips.extremes G.good G.color G.full I J K O U.symm Z.symm W with V|V
    · exact ⟨l,h,I,J,K,V.1,V.2.1,V.2.2.1⟩
    exact ⟨h,l,J,I,K.symm,V.1,V.2.1,V.2.2.1⟩
  have P:=pure_minor G I J K O U.symm Z.symm V F₁
  have N {j:F} {u:ℕ} (X:u<3^2) (C:f (put j u)=B):j=i ∨ j=l:=by
    have D:j≠h:=by
      rintro rfl
      have M:0<groupSize 3 2 (f ∘ put j) B:=card_pos.mpr
        ⟨u,mem_filter.mpr ⟨mem_range.mpr X,C⟩⟩
      exact M.ne' F₂
    exact (show ∀i l h j:F,i≠l → i≠h → l≠h → j≠h → j=i ∨ j=l by decide) i l h j I J K D
  obtain ⟨j,u,M,rfl⟩:=breakdown X
  obtain ⟨k,v,N₁,rfl⟩:=breakdown Y
  by_cases J₁:j=k
  · subst k
    exact no_self G.good.lip N₁ (L _ X C)
  rcases N N₁ D with E|rfl
  · have V₁:j=l:=(N M C).resolve_left (fun H=>J₁ (H.trans E.symm))
    subst j
    rw [←neg_sub (put l u:ℤ),←neg_sub (z (put l u)),rev_wt]
    exact no_link G.good.lip P V (Ne.symm J₁) N₁ M C (L _ Y D)
  exact no_link G.good.lip P V J₁ M N₁ D (L _ X C)

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
