import TorusFiveHoleSet
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}

inductive Route (p:ℕ) [Fact p.Prime] : ℕ → (ℕ→ℤ) → ℕ → Prop
 | endAt {z:ℕ→ℤ} (act:Active (root p z)) : Route p 0 z 1
 | drop {a k:ℕ} {z:ℕ→ℤ} (q:Quiet p (a+1) z)
     (next:Route p a (Torus.Tree.cut p (a+1) z) k) : Route p a z k
 | follow {a k:ℕ} {z:ℕ→ℤ} {i:ZMod p} (flat:¬Active (root p z))
     (live:¬Quiet p (a+1) (child z i))
     (next:Route p a (child z i) k) : Route p (a+1) z k
 | use {a k:ℕ} {z:ℕ→ℤ} {i l:ZMod p} (act:Active (root p z))
     (li:l≠i) (eq:root p z l=root p z i)
     (next:Route p a (child z i) k) : Route p (a+1) z (k+1)

theorem low_impossible (odd:2<p) (h:Feasible p (a+1) (a+1) z) : False := by
  have g := (feasible_iff (Nat.succ_pos a) le_rfl).mp ⟨_,h⟩
  have b := index_floor p (Nat.succ_pos a)
  rw [floorExp,ite_eq_right odd.ne'] at b
  omega

theorem Route.empty (odd:2<p) (walk:Route p a z k)
    (h:Feasible p (a+1) (a+1+(b+1)) z) : Vacant p a b k z := by
  induction walk generalizing b with
  | @endAt z act =>
    obtain ⟨i,l,li,eq⟩ := h.duplicate odd
    obtain ⟨r,g⟩ := h.slot act li eq
    refine ⟨_,put_lt i (Nat.pow_pos (prime p).pos (n:=0)),{(0,r)},card_singleton _,?_⟩
    intro w hw
    rw [mem_singleton.mp hw]
    exact ⟨Nat.zero_le _,g _ (Nat.pow_pos (prime p).pos)⟩
  | drop q _ ih =>
    cases b with
    | zero => exact (low_impossible odd (h.cut q)).elim
    | succ b => exact Vacant.up h.lip q (ih (h.cut q))
  | @follow a k z i _ _ _ ih =>
    rw [show a+1+1+(b+1)=a+1+(b+1)+1 by omega] at h
    exact Vacant.keep h (ih (h.restrict i))
  | @use a k z i l act li eq _ ih =>
    rw [show a+1+1+(b+1)=a+1+(b+1)+1 by omega] at h
    exact Vacant.step h (ih (h.restrict i)) act li eq

theorem Route.limit (odd:2<p) (walk:Route p a z k)
    (h:Feasible p (a+1) (a+1+(b+1)) z) :
    (a+1)*(p-1)+k ≤ (b+1)*(p-1)+1 :=
  (walk.empty odd h).bound h le_rfl

#print axioms Route.limit
end Torus.Pencil
