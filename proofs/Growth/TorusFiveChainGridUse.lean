import TorusFiveChainGridHeld
import TorusFiveChainGridOdd
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable {B:Board} {small:Bool} {d:ℤ} {s l u:List I23} {w:ℕ} {xs ys:List (ℕ×ℕ)}

theorem Agenda.reject (stage:B.Stage small) (t:Agenda B small d xs l)
    (h:Held B small d l s w) (a:fail small xs (s.map B.key) w=true) : False:=by
  induction t generalizing s w with
  | nil => simp [fail] at a
  | @cons i l m p xs live go litAt fresh order odd tail ih =>
    rw [fail] at a
    obtain ⟨b,e,q⟩:=swept (h.openSet i List.mem_cons_self) litAt a
    have H:=h.advance stage live go fresh (b:=b)
      (fun j hj=>q (B.key j) (h.openSet j (List.mem_cons_of_mem _ hj)) (order j hj))
      (fun j hj=>q (B.key j) (h.odd j hj) (.inl (odd j hj)))
    rcases Bool.or_eq_true _ _ |>.mp e with z|z
    · obtain ⟨r,j⟩:=Bool.and_eq_true _ _ |>.mp z
      have g:=stage.2 (by simpa using r)
      exact (not_lt.mpr (B.available g H.odd)) (of_decide_eq_true j)
    exact ih H z

theorem Seeds.reject (stage:B.Stage small) (t:Seeds B small d l ys u)
    (z:Agenda B small d xs l) (h:Held B small d u s w)
    (a:start small ys xs (s.map B.key) w=true) : False:=by
  induction t generalizing s w with
  | nil => exact z.reject stage h a
  | @cons i v p ys live go fresh tail ih =>
    rw [start,h.openSet i List.mem_cons_self,Bool.not_true,Bool.false_or] at a
    exact ih (h.advance stage live go fresh
      (fun j hj=>h.openSet j (List.mem_cons_of_mem _ hj)) h.odd) a

theorem Seeds.impossible (stage:B.Stage small) (t:Seeds B small d l ys u)
    (z:Agenda B small d xs l)
    (a:start small ys xs [] fullBits=true) : False:=
  t.reject stage z (Held.init B small d u) a

#print axioms Seeds.impossible
end

end Torus.Chain
