import TorusFiveArborBranchRayFernScreen
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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


theorem Screened.uniform (W:Screened m d z f A r) (R:r≠0)
    (H:Feasible 3 (m+1) n z) (P:PartialPrefix 3 (m+1) d z f A)
    (V:∀i:F,3^m<2*matrix f m i A)
    (M:∀i:F,∃B:F,stripe m f (tint 3 d z) A i B=matrix f m i A):
    PartialPrefix 3 (m+1) (d+1) z f A:=by
  choose g G using M
  have K (i l:F) (I:i≠l):g l-g i≠r*(l-i):=by
    intro E
    have :=W.add I E
    rw [G,G] at this
    have :=V i;have :=V l;omega
  have D (i l:F):g i=g l:=by
    by_contra E
    have I:i≠l:=fun U=>E (congrArg g U)
    obtain ⟨h,J,L⟩:=Torus.Pencil.Trio.other I
    have F₁:g l-g i=(-r)*(l-i) ∧ g h-g i=(-r)*(h-i):=by
      exact (show ∀i l h r x y z:F,i≠l → i≠h → l≠h → r≠0 → x≠y →
        y-x≠r*(l-i) → z-x≠r*(h-i) → z-y≠r*(h-l) →
        y-x=(-r)*(l-i) ∧ z-x=(-r)*(h-i) by decide +kernel)
        i l h r _ _ _ I L.symm J.symm R E (K i l I) (K i h L.symm) (K l h J.symm)
    have E₁:0<stripe m f (tint 3 d z) A i (g i):=by rw [G];have :=V i;have :=(show 0<3^m by positivity);omega
    obtain ⟨x,X,C,Y⟩:=stripe_point E₁
    have U:=(stripe_cost P X C Y (-r)).trans (load_any H.free (put_lt i X) (neg_ne_zero.mpr R))
    rw [rays_ext _ I L.symm J.symm,←F₁.1,←F₁.2,add_sub_cancel,add_sub_cancel,G,G] at U
    have :=V l;have :=V h;omega
  intro u U C w Y E
  obtain ⟨i,x,X,rfl⟩:=breakdown U
  obtain ⟨l,y,W₁,rfl⟩:=breakdown Y
  apply equal_tint (P _ U C _ Y E)
  rw [stripe_eq (G i) X C,stripe_eq (G l) W₁ E,D i l]

theorem whole_pair (P:Fit 1 d z f A) (V:∀i:F,matrix f 1 i A=2) (i:F):
    ∃B:F,stripe 1 f (tint 3 d z) A i B=matrix f 1 i A:=by
  have J:0<(pocket 1 f A i).card:=by rw [pocket_size,V];decide
  obtain ⟨x,X⟩:=card_pos.mp J
  obtain ⟨U,C,E⟩:=pocket_info X
  refine ⟨tint 3 d z x,fullstripe ?_⟩
  intro y Y
  obtain ⟨W,D,K⟩:=pocket_info Y
  have G:(↑(3:ℕ):ℤ)^1∣(y:ℤ)-x:=by
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,E,K]
  have L:=P x U C y W D G
  rw [add_comm 1] at L
  exact Pure.z_tint ((pow_dvd_pow _ (show d≤d+1 by omega)).trans L) L

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
