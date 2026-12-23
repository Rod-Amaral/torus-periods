import TorusFiveArborBranchRayThicketWind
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


def Dense (a:ℕ) (f:ℕ→F) (A:F):Prop:=∃N:ℕ,3^a<2*N ∧ Quorum.Pack a f A 1 N

theorem Wind.next (G:Wind (a+1) D z f A) (H:Lip 3 z)
    (Q:∀i:F,Dense a (f ∘ put i) A)
    (Z:∀i:F,PartialPrefix 3 (a+1) D (child z i) (f ∘ put i) A)
    (K:a+1<d) (V:d<D) (P:PartialPrefix 3 (a+2) d z f A):
    PartialPrefix 3 (a+2) (d+1) z f A:=by
  intro u U C w W E
  obtain ⟨i,x,X,rfl⟩:=breakdown U
  obtain ⟨l,y,Y,rfl⟩:=breakdown W
  by_cases I:i=l
  · subst l
    exact child_same H (Z i) V X C Y E
  apply equal_tint (P _ U C _ W E)
  by_contra M
  let B:=tint 3 d z (put i x)
  let C₁:=tint 3 d z (put l y)
  let r:=(C₁-B)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr M) (sub_ne_zero.mpr (Ne.symm I))
  have L:C₁-B=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm I))).symm
  obtain ⟨q,U₁,H₁⟩:=Q i
  obtain ⟨p,V₁,H₂⟩:=Q l
  have K₁ (x':ℕ) (X':x'<3^(a+1)) (C':f (put i x')=A):tint 3 d z (put i x')=B:=
    Pure.z_tint (P _ U C _ (put_lt i X') C') (child_same H (Z i) V X C X' C')
  have K₂ (y':ℕ) (Y':y'<3^(a+1)) (E':f (put l y')=A):tint 3 d z (put l y')=C₁:=
    Pure.z_tint (P _ W E _ (put_lt l Y') E') (child_same H (Z l) V Y E Y' E')
  have :=(G.rays d K V _ R).press P I L H₁ H₂ K₁ K₂
  omega

theorem Wind.join (G:Wind (a+1) D z f A) (H:Lip 3 z)
    (T:Tint 3 (a+2) (a+1) z f)
    (Q:∀i:F,Dense a (f ∘ put i) A)
    (Z:∀i:F,Gain (a+1) D (child z i) (f ∘ put i) A)
    (J:a+1<D):Gain (a+2) D z f A:=by
  refine ⟨?_,Z⟩
  suffices K:∀d:ℕ,a+1<d→d≤D→PartialPrefix 3 (a+2) d z f A from K D J le_rfl
  intro d K
  induction d,K using Nat.le_induction with
  | base=>exact fun _=>agree_digit T A
  | succ d K ih=>exact fun V=>G.next H Q (fun i=>(Z i).share) K V (ih (by omega))

end Torus.Pencil.Arbor.Depth.BranchRay.Thicket
