import TorusFiveRiseLight
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i l:ZMod p} {A N:ℕ} {Z:ℕ→ℤ}

variable {k:ℕ}

def Bill (p a n k:ℕ) [Fact p.Prime] (z:ℕ→ℤ) :=
  ∃ u v, a=u+1 ∧ n=u+1+(v+1) ∧ Shortfall p u v k z

theorem Below.return_bill (h:Feasible p A N Z) (u:Below p A N Z a n z) :
    Bill p a n k z → Bill p A N k Z := by
  induction u with
  | start => exact id
  | @branch a n z t i ih =>
    rintro ⟨c,b,rfl,rfl,g⟩
    exact ih ⟨c+1,b,rfl,by omega,Shortfall.down (t.valid h).lip g⟩
  | @lower a n z t q ih =>
    rintro ⟨c,b,rfl,rfl,g⟩
    exact ih ⟨c,b+1,rfl,rfl,Shortfall.restore (t.valid h).lip q g⟩


theorem Below.bill_limit (h:Feasible p A N Z) (u:Below p A N Z a n z)
    (v:Bill p a n k z) : p*(2*A*(p-1))+k≤p*(N*(p-1)+1) := by
  obtain ⟨c,b,rfl,rfl,w⟩:=u.return_bill h v
  have g:=w.bound h
  rw [Nat.add_mul (c+1) (b+1),Nat.mul_assoc 2,add_assoc _ ((b+1)*_) 1,
    mul_add p ((c+1)*(p-1))]
  rw [mul_left_comm p 2]
  omega

theorem Below.ternary_branch {i l:ZMod 3}
    (h:Feasible 3 A N Z) (le:N≤2*A+1) (u:Below 3 A N Z (a+3) n z)
    (act:Active (root 3 z)) (li:l≠i) (e:root 3 z l=root 3 z i) :
    Prefix 3 (a+2) (a+1) (child z i) := by
  have H:=u.valid h
  obtain ⟨b,hb⟩:=Nat.exists_eq_add_of_le (H.high_odd (by decide))
  have eq:n=a+2+(b+1)+1:=by omega
  rw [eq] at H
  refine Shortfall.plus (by decide) (H.restrict i) ?_ (no_second H.lip H.free act i)
  intro w
  have t:=Shortfall.active H act li e w
  have y:=u.bill_limit h (k:=10) ⟨a+2,b,rfl,by omega,t⟩
  omega

#print axioms Below.bill_limit
#print axioms Below.ternary_branch

end Torus.Pencil
