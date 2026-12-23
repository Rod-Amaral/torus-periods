import TorusFiveArborFrondMerge
import TorusFiveArborBarrierRate
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Frond
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w D K c : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h A B C : F} {f:ℕ → F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Chain.Divide Torus.Chain.Canopy.Jump Torus.Chain.Canopy.Energy
variable {U:Finset ℕ}

open Torus.Pencil.Arbor.Depth.Fringe
local notation "Trial" => Torus.Pencil.Arbor.Depth.Fringe.Stage

theorem combined (i:F) (P:∀l:F,l≠i→Solid 3 m (f ∘ put l) A)
    (Q:3^m≤2*groupSize 3 m (f ∘ put i) A):5*3^(m+1)≤6*groupSize 3 (m+1) f A:=by
  rw [Density.count,Fringe.triples,pow_succ']
  rcases (show ∀j:F,j=0∨j=1∨j=2 by decide) i with rfl|rfl|rfl
  · have := solid_card (P 1 (by decide))
    have := solid_card (P 2 (by decide))
    omega
  · have := solid_card (P 0 (by decide))
    have := solid_card (P 2 (by decide))
    omega
  have := solid_card (P 0 (by decide))
  have := solid_card (P 1 (by decide))
  omega

theorem single (G:Trial a D c (t+1) z f) (W:2*(a+2)+c≤heightIndex 3 (a+2))
    (N:Alone (a+t+2) D z f B) (P:∀l:F,l≠i→Solid 3 (a+t+2) (f ∘ put l) A):
    Typical (a+t+2) D (t+1) z f A B:=by
  have K:Except (a+t+2) D (t+1) z f A B:=by
    intro x X V
    obtain ⟨l,u,U,rfl⟩:=breakdown X
    have I:l=i:=by
      by_contra J
      exact V (P _ J u U)
    subst l
    have M:=private_full (i:=i) G W
      (fun l J y Y=>fun E=>V (E.symm.trans (P _ J _ Y))) U rfl
    exact ⟨N _ ⟨_,put_lt i U,rfl,_,M⟩,M⟩
  refine ⟨combined i P ?_,K⟩
  have R:∀x<3^(a+t+2),(f ∘ put i) x≠A → (f ∘ put i) x=B:=fun x X V=>
    (K _ (put_lt i X) V).1
  by_cases E:B=A
  · have S:Solid 3 (a+t+2) (f ∘ put i) A:=by
      intro x X
      by_contra L
      exact L ((R x X L).trans E)
    rw [solid_card S]
    omega
  have V:=two_sum R
  have I:i+1≠i:=by simp
  have Q:=half G W I.symm E (P _ I)
  omega

end Torus.Pencil.Arbor.Depth.Frond
