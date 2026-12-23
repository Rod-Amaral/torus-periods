import TorusFiveArborBranchRayFloePrice
namespace Torus.Pencil.Arbor.Depth.BranchRay.Floe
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

theorem Trail.peaked (G:Trail 1 z f A B C) (Y:14≤matrix f 3 h A):
    ∃N:ℕ,5≤N ∧ Quorum.Pack 2 (f ∘ put h) A 1 N:=by
  obtain ⟨D,M,_⟩:=(G.down h).ledger
  refine ⟨D.win A,?_,M.win A⟩
  have :=M.scale.room A
  unfold matrix at Y
  rw [M.count] at Y
  norm_num at this
  omega

theorem Trail.fixed (G:Trail 1 z f A B C) (P:PartialPrefix 3 4 d z f A) (V:d<6)
    (Y:14≤matrix f 3 h A) (X:x<3^3) (E:f (put h x)=A):
    Fixed 3 d z f A h (tint 3 d z (put h x)):=by
  intro y U D
  exact Pure.z_tint (P _ (put_lt h X) E _ (put_lt h U) D)
    (child_same G.good.lip ((G.down h).price Y).agree V X E U D)



theorem Trail.cost (G:Trail 1 z f A B C) (Y:14≤matrix f 3 h A)
    (K:∀i:F,matrix f 3 i A≤matrix f 3 h A)
    (W:Across M z f A) (N:¬PartialPrefix 3 4 6 z f A):
    ∃i l:F,i≠h ∧ i≠l ∧ h≠l ∧ matrix f 3 i A≤13 ∧
      3*(matrix f 3 h A+matrix f 3 l A)≤2*M:=by
  by_contra R
  apply N
  have E:0<groupSize 3 3 (f ∘ put h) A:=lt_of_lt_of_le (by decide:0<14) Y
  obtain ⟨y,Y₀⟩:=card_pos.mp E
  obtain ⟨Y₀,D⟩:=mem_filter.mp Y₀
  have U₀:=mem_range.mp Y₀
  suffices Z:∀d:ℕ,3<d→d≤6→PartialPrefix 3 4 d z f A from Z 6 (by decide) le_rfl
  intro d U
  induction d,U using Nat.le_induction with
  | base=>exact fun _=>agree_digit G.color A
  | succ d U ih=>
    intro V
    have P:=ih (by omega)
    have Q:=G.fixed P V Y U₀ D
    have F₁ (x:ℕ) (X:x<3^4) (C₀:f x=A):tint 3 d z (put h y)=tint 3 d z x:=by
      obtain ⟨i,x,X₁,rfl⟩:=breakdown X
      by_cases I:i=h
      · subst i;exact (Q _ X₁ C₀).symm
      by_contra O
      let r:=(tint 3 d z (put h y)-tint 3 d z (put i x))/(h-i)
      have R₀:r≠0:=div_ne_zero (sub_ne_zero.mpr O) (sub_ne_zero.mpr (Ne.symm I))
      have R₁:tint 3 d z (put h y)-tint 3 d z (put i x)=r*(h-i):=
        (div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm I))).symm
      have L:matrix f 3 i A≤13:=by
        by_contra! L
        obtain ⟨n,S,P₀⟩:=G.peaked L
        obtain ⟨m,T,P₁⟩:=G.peaked Y
        have :=(G.wind.rays _ U V r R₀).press P I R₁ P₀ P₁ (G.fixed P V L X₁ C₀) Q
        norm_num at this
        omega
      obtain ⟨l,J,N₀⟩:=Torus.Pencil.Trio.other I
      have L₁:=W.bound G.good.lip P U V I N₀.symm J.symm X₁ C₀ rfl Q R₀
        (by linear_combination R₁)
      rw [min_eq_right (K l)] at L₁
      exact R ⟨i,l,I,N₀.symm,J.symm,L,L₁⟩
    exact fun x X C₀ v V₀ D₀=>equal_tint (P _ X C₀ _ V₀ D₀)
      ((F₁ _ V₀ D₀).symm.trans (F₁ _ X C₀))


end Torus.Pencil.Arbor.Depth.BranchRay.Floe
