import TorusFiveSlackCross
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y h:ℕ} {r i l:ZMod p} {S:Finset (ℕ × ZMod p)}


theorem quiet_level (u:Feasible p (a+1) (n+1) z) (q:Quiet p (a+1) z) (nr:r≠0)
    (room:∀x<p^(a+1),load (a+1) 1 r z x<p^a) :
    Quiet p (a+1) (Torus.Tree.cut p (a+1) z) := by
  have v:=u.cut q
  exact spare v.lip (limited v.free) nr (fun x hx=>by
    rw [←shift_load u.lip q 0 r hx];exact room _ hx)

variable {j t:ZMod p}

theorem forbid_level (u:Feasible p (a+2) (n+2) z)
    (flat:¬Active (root p z)) (nr:r≠0) (f:cross 1 1 r z i j.val≠0)
    (x:ℕ) (hx:x<p^a) :
    load (a+1) 1 r (child z i) (put j x)<p^a := by
  have m:=load_any (d:=1) u.free (put_lt i (put_lt j hx)) nr
  rw [load_step u.lip,scale_cross u.lip flat,pow_succ'] at m
  have b:=Nat.mul_pos (Nat.pos_of_ne_zero f) (Nat.pow_pos (prime p).pos (n:=a))
  exact lt_of_mul_lt_mul_left (by omega: p*load (a+1) 1 r (child z i) (put j x)<p*p^a) (Nat.zero_le _)

theorem forbid_lower (u:Feasible p (a+3) (n+3) z)
    (flat:¬Active (root p z)) (nr:r≠0) (f:cross 1 1 r z i j.val≠0)
    (act:Active (root p (child z i))) :
    Quiet p (a+1) (Torus.Tree.cut p (a+1) (child (child z i) j)) := by
  have v:=u.restrict i
  apply quiet_level (v.restrict j) (no_second v.lip v.free act j) nr
  intro x hx
  have m:=forbid_level u flat nr f x hx
  rw [load_step v.lip,pow_succ'] at m
  exact lt_of_mul_lt_mul_left (by omega:
    p*load (a+1) 1 r (child (child z i) j) x<p*p^a) (Nat.zero_le _)

theorem no_internal (u:Feasible p (a+3) (n+3) z)
    (flat:¬Active (root p z)) (nr:r≠0) (f:cross 1 1 r z i j.val≠0)
    (act:Active (root p (child z i))) (hx:x<p^(a+1)) :
    load (a+2) 1 r (child z i) (put j x)=0 := by
  have v:=u.restrict i
  have m:=forbid_level u flat nr f x hx
  rw [load_step v.lip] at m ⊢
  have Q:=no_second v.lip v.free act
  rw [active_cross v.lip Q j r x (by omega),shift_load (Lip.sub v.lip j) (Q j) 0 r hx,
    (forbid_lower u flat nr f act) _ hx r (mem_units.mpr nr)]
  simp

#print axioms forbid_level
#print axioms no_internal

end Torus.Pencil
