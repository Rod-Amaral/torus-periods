import TorusFiveShadeForce
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i j l C B:ZMod p} {A N:ℕ} {Z:ℕ→ℤ} {f:ℕ→ZMod p}


theorem Canopy.many (c:Canopy p C a f) : Majority p a f C := by
  cases c with
  | base s => exact s.many
  | step q _ _ => exact all_majority q

theorem Tint.same_near (v:Tint p (a+2) d z f) (odd:2<p) (h:Feasible p A N Z) (le:N≤2*A+1)
    (u:Below p A N Z (a+2) (n+1) z)
    (live:¬Quiet p (a+1) (child z j)) (hd:0<d)
    (b:Near p (a+1) (f ∘ put i) B) (c:Canopy p C (a+1) (f ∘ put j)) : B=C := by
  by_cases e:i=j
  · subst j; exact b.many.unique c.many
  by_contra g
  let r:=(B-C)/(i-j)
  have nr:r≠0:=div_ne_zero (sub_ne_zero.mpr g) (sub_ne_zero.mpr e)
  have H:=u.valid h
  have m:PartialPrefix p (a+1) d (child z j) (f ∘ put j) C:=by
    intro x hx ex y hy ey
    have q:=(v.diff (put_lt j hx) (put_lt j hy)).mp (ex.trans ey.symm)
    rw [dy H.lip,pow_succ'] at q
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp q
  apply c.forces odd h le (u.branch j) live hd m (r:=r)
  intro x hx ex
  have rel:B-C=r*(i-j):=(div_mul_cancel₀ _ (sub_ne_zero.mpr e)).symm
  have l:=v.count (i:=j) hx ex e rel
  have s:mass p (a+1) d z j x r i≤cross (a+1) d r z j x:=
    single_le_sum (f:=mass p (a+1) d z j x r) (fun _ _=>Nat.zero_le _) (mem_univ i)
  have U:=load_any (d:=d) H.free (put_lt j hx) nr
  rw [load_step H.lip] at U
  have W:=Nat.mul_le_mul_left (2*p) ((Nat.add_le_add_right (l.trans s) _).trans U)
  rw [mul_add,mul_left_comm (2*p) p] at W
  unfold Near at b
  apply Nat.le_of_mul_le_mul_left _ (prime p).pos
  rw [←pow_succ']
  omega

#print axioms Tint.same_near

end Torus.Pencil
