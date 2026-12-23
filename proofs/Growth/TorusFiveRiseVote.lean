import TorusFiveRiseJoint
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i l:ZMod p} {A N:ℕ} {Z:ℕ→ℤ}


variable {f:ℕ→ZMod p} {j B C:ZMod p}

theorem Tint.same_live (v:Tint p (a+2) d z f) (h:Feasible p (a+2) n z)
    (live:¬Quiet p (a+1) (child z j)) (hd:0<d)
    (b:Majority p (a+1) (f ∘ put i) B) (c:Solid p (a+1) (f ∘ put j) C) : B=C := by
  by_cases e:i=j
  · subst j; exact b.unique c.many
  by_contra g
  let r:=(B-C)/(i-j)
  have nr:r≠0:=div_ne_zero (sub_ne_zero.mpr g) (sub_ne_zero.mpr e)
  have m:Prefix p (a+1) d (child z j):=by
    intro x hx y hy
    have q:=(v.diff (put_lt j hx) (put_lt j hy)).mp ((c x hx).trans (c y hy).symm)
    rw [dy h.lip,pow_succ'] at q
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp q
  have t:=h.live_half live hd m nr
  have pos:=Nat.pow_pos (prime p).pos (n:=a+1)
  have rel:B-C=r*(i-j):=(div_mul_cancel₀ _ (sub_ne_zero.mpr e)).symm
  have f':f (put j 0)=C:=c 0 pos
  have l:=v.count pos f' e rel
  have s:mass p (a+1) d z j 0 r i≤cross (a+1) d r z j 0:=
    single_le_sum (f:=mass p (a+1) d z j 0 r) (fun _ _=>Nat.zero_le _) (mem_univ i)
  exact b.not_ge ((Nat.mul_le_mul_left 2 (l.trans s)).trans t)

#print axioms Tint.same_live

end Torus.Pencil
