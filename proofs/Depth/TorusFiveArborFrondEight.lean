import TorusFiveArborFrondRoom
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

theorem one_ninth (S:Large a K c) (W:2*(a+2)+c≤heightIndex 3 (a+2))
    (G:Trial a (t+1) c t z f)
    (N:Alone (a+t+1) (t+1) z f B) (M:Moves 3 (a+t+2) f):
    9*groupSize 3 (a+t+2) f B≤3^(a+t+2):=by
  apply ninth S W G N M
  · intro x X C y Y E
    exact (G.tint.diff X Y).mp (C.trans E.symm)
  cases t with
  | zero=>
    have F₀:Solid 3 (a+2) f B:=fun x X=>N _ ⟨x,X,rfl,G.all M X⟩
    obtain ⟨x,X,y,Y,L⟩:=M
    exact False.elim (L ((F₀ _ X).trans (F₀ _ Y).symm))
  | succ t=>exact light W G N M

theorem eight (S:Large a K c) (W:2*(a+2)+c≤heightIndex 3 (a+2)) (J:0<a)
    (H:Feasible 3 (a+t+2) (2*(a+t+2)+c) z) (T:Tint 3 (a+t+2) t z f)
    (N:¬Fringe.Rich (a+t+1) (t+1) z f):
    ∃A B:F,8*3^(a+t+2)≤9*groupSize 3 (a+t+2) f A ∧ Except (a+t+1) (t+1) t z f A B:=by
  have G:=initial S J H T
  by_cases M:Moves 3 (a+t+2) f
  · have E:∃B:F, Alone (a+t+1) (t+1) z f B:=by
      by_cases L:∃B:F, Appears (a+t+1) (t+1) z f B
      · obtain ⟨B,Q⟩:=L
        exact ⟨B,fun C P=>by by_contra V; exact N ⟨C,B,V,P,Q⟩⟩
      exact ⟨0,fun _ P=>False.elim (L ⟨_,P⟩)⟩
    obtain ⟨B,Q⟩:=E
    obtain ⟨A,R⟩:=main G W Q
    have :=one_ninth S W G Q M
    have :=two_sum (f:=f) (m:=a+t+2) (A:=A) (B:=B) (fun u X C=>(R.2 _ X C).1)
    exact ⟨A,B,by omega,R.2⟩
  refine ⟨f 0,0,?_,(banal (still M)).2⟩
  rw [solid_card (still M)]
  omega

end Torus.Pencil.Arbor.Depth.Frond
