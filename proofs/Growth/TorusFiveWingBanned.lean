import TorusFiveWingActions
import TorusFiveWingExtended
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

variable {v':ℕ} {R:K→ℕ} {s:Vec}

def Banned (s:Vec) (x y v:ℕ):Prop :=
   ∀R M,arrangementOf R=s → Plays R M → (payable M x y v ∨ payable M y x v) →
       extendable M x y v → False

theorem Plays.get {a:ℕ} (H:Plays R M) (P:R i=a) (V:deck a≠[]):encode (M i)∈deck a:=by
  subst a;exact H i V

theorem Tested.banned (T:Tested s x y v'):Banned s x y v':=by
  intro R M E H Q _
  obtain ⟨A,B,C,P⟩:=T
  obtain ⟨i,U,⟨V,W⟩|⟨V,W⟩⟩:=arrangementOf.order R s E
  · have D:=P _ (H.get U A) _ (H.get V B) _ (H.get W C)
    rw [in_order] at D
    exact Q.elim (fun h=>D.1 (h.shift i)) (fun h=>D.2 (h.shift i))
  have D:=P _ (H.get U A) _ (H.get V B) _ (H.get W C)
  rw [reverse_order] at D
  exact Q.elim (fun h=>D.2 (h.reverse i)) (fun h=>D.1 (h.reverse i))

theorem extendable.swap (H:extendable M x y v'):extendable M y x v':=by
  simpa only [extendable,lastDeck,min_comm (slot y) (slot x),max_comm (slot y) (slot x)] using H

def avoids (s:Vec) (a b c:ℕ) : Prop:=
   ∀x y v:ℕ,Banned s x y v → 3*x≤min a b+2 → 3*y≤max a b+2 → 3*v≤c+2 → False

theorem avoid (cap:FitsSlots 3 4 4 z) (H:Plays R (lines z h p 2)):
    avoids (arrangementOf R) (farther z h p 3 1) (farther z h p 3 2) (farther z h p 3 0):=by
  intro x y v A X Y Z
  rcases le_total (farther z h p 3 1) (farther z h p 3 2) with E|E
  · rw [min_eq_left E] at X
    rw [max_eq_right E] at Y
    exact A _ _ rfl H (.inl (pay cap X Y Z)) (extended cap X Y Z)
  rw [min_eq_right E] at X
  rw [max_eq_left E] at Y
  exact A _ _ rfl H (.inr (pay cap Y X Z)) (extended cap Y X Z).swap

#print axioms Tested.banned
#print axioms avoid

end Torus.Pencil.Fuse.Wing
