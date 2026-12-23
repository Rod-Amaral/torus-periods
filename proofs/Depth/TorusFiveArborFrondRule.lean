import TorusFiveArborFrondSingle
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

theorem main (G:Trial a D c t z f) (W:2*(a+2)+c≤heightIndex 3 (a+2))
    (N:Alone (a+t+1) D z f B):∃A:F,Typical (a+t+1) D t z f A B:=by
  induction t generalizing z f with
  | zero=>
    have L:¬Moves 3 (a+2) f:=by
      intro M
      have E:Solid 3 (a+2) f B:=fun x X=>N _ ⟨x,X,rfl,G.all M X⟩
      obtain ⟨x,X,y,Y,V⟩:=M
      exact V ((E _ X).trans (E _ Y).symm)
    exact ⟨_,banal (still L)⟩
  | succ t ih=>
    by_cases M:∀i:F,∃l:F,l≠i ∧ Moves 3 (a+t+2) (f ∘ put l)
    · apply common G W
      intro i
      obtain ⟨l,I,X⟩:=M i
      exact ih (descend G I X) (fun C V=>N C (V.up G.good))
    push Not at M
    obtain ⟨i,P⟩:=M
    have I:i+1≠i:=by simp
    have S:=still (P _ I)
    refine ⟨(f ∘ put (i+1)) 0,single (i:=i) G W N ?_⟩
    intro l J
    have Q:=still (P l J)
    have E:=compare G W (heavy Q) (heavy S)
    exact fun x X=>(Q x X).trans E

theorem at_most_one (G:Trial a D c t z f) (W:2*(a+2)+c≤heightIndex 3 (a+2))
    (N:¬Fringe.Rich (a+t+1) D z f):
    ∃A B:F,Typical (a+t+1) D t z f A B:=by
  have E:∃B:F, Alone (a+t+1) D z f B:=by
    by_cases L:∃B:F, Appears (a+t+1) D z f B
    · obtain ⟨B,Q⟩:=L
      exact ⟨B,fun C P=>by by_contra V; exact N ⟨C,B,V,P,Q⟩⟩
    exact ⟨0,fun _ P=>False.elim (L ⟨_,P⟩)⟩
  obtain ⟨B,Q⟩:=E
  obtain ⟨A,R⟩:=main G W Q
  exact ⟨A,B,R⟩

end Torus.Pencil.Arbor.Depth.Frond
