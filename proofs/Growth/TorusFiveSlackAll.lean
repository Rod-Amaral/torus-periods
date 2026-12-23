import TorusFiveSlackLower
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y h:ℕ} {r i l:ZMod p} {S:Finset (ℕ × ZMod p)}


theorem Shortfall.active (u:Feasible p (a+2) n z) (v:Active (root p z)) (li:l≠i)
    (eq:root p z l=root p z i) (w:Shortfall p a b k (child z i)) :
    Shortfall p (a+1) b (p+k) z :=
  w.add (fun _ hx=>waste_active u v li eq hx b)

theorem Shortfall.exit (u:Feasible p (a+2) n z) (live:¬Quiet p (a+2) z)
    (flat:¬Active (root p z)) (q:Quiet p (a+1) (child z i))
    (w:Shortfall p a b k (child z i)) : Shortfall p (a+1) b (p+k) z := by
  apply w.add
  intro x hx
  have g:=u.exit_holes live flat q 1 (mem_units.mpr one_ne_zero) x hx
  exact le_trans (Nat.add_le_add_right g.gap _) (waste_single u.lip one_ne_zero q x b)

theorem Feasible.short2 (odd:2<p) (u:Feasible p (a+2) (a+2+(b+1)) z) :
    Shortfall p (a+1) b (p+1) z := by
  induction a using Nat.strong_induction_on generalizing z b with
  | ind a ih =>
    induction b generalizing z with
    | zero => have := u.level_one odd; omega
    | succ b inner =>
      by_cases q:Quiet p (a+2) z
      · exact Shortfall.restore u.lip q (inner (u.cut q))
      rw [show a+2+(b+1+1)=a+1+(b+1+1)+1 by omega] at u
      by_cases act:Active (root p z)
      · obtain ⟨i,l,li,eq⟩:=u.duplicate odd
        exact (Shortfall.active u act li eq ((u.restrict i).short1 odd)).weak (by omega)
      by_cases v:∃ i:F,Quiet p (a+1) (child z i)
      · obtain ⟨i,hi⟩:=v
        exact (Shortfall.exit u q act hi ((u.restrict i).short1 odd)).weak (by omega)
      cases a with
      | zero=>
        rw [show 0+1+(b+1+1)+1=0+2+(b+1+1) by omega] at u
        exact short_two (u.narrow odd)
      | succ a=>exact Shortfall.down u.lip (ih a (by omega) (u.restrict (0:F)))

theorem Shortfall.bound (u:Feasible p (a+1) (a+1+(b+1)) z)
    (w:Shortfall p a b k z) :
    p*((a+1)*(p-1))+k≤p*((b+1)*(p-1)+1) := by
  obtain ⟨x,hx,t⟩:=w
  have e:=Nat.mul_le_mul_left p (u.waste_bound le_rfl hx)
  rw [mul_add,←mul_assoc p ((b+1)*(p-1)+1)] at e
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (prime p).pos (n:=a))
  rw [add_mul,mul_assoc p]
  exact le_trans (Nat.add_le_add_left t _) e

#print axioms Feasible.short2
#print axioms Shortfall.bound

end Torus.Pencil
