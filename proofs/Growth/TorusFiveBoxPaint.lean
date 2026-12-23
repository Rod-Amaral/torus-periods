import TorusFiveBoxQuarter
namespace Torus.Refine
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}


def paintQ (q x:ℕ) : ℕ := x^2%q + (if 2*(x%q)<q then 0 else q)

theorem paint_lt (hq:0<q) : paintQ q x < 2*q := by
  have:=Nat.mod_lt (x^2) hq
  unfold paintQ
  split <;> omega

theorem paint_mod (q x:ℕ) : (paintQ q x:ZMod q)=(x:ZMod q)^2 := by
  unfold paintQ
  split <;> simp [ZMod.natCast_mod]

theorem paint_mate (e:x≡y [MOD q]) : paintQ q x = paintQ q y:=by
  have E:x^2%q=y^2%q:=e.pow 2
  change x%q=y%q at e
  rw [paintQ,paintQ,E,e]

theorem paint_lock (hp:q.Prime) (e:paintQ q x=paintQ q y) : x≡y [MOD q] := by
  let : Fact q.Prime:=⟨hp⟩
  have a:=Nat.mod_lt (x^2) hp.pos
  have b:=Nat.mod_lt (y^2) hp.pos
  have v: (x:ZMod q)^2=(y:ZMod q)^2:=by rw [←paint_mod,←paint_mod,e]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp v with m|m
  · exact (ZMod.natCast_eq_natCast_iff x y q).mp m
  have w : q ∣ (x%q+y%q):= by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,ZMod.natCast_mod,ZMod.natCast_mod,m,neg_add_cancel]
  have i:=Nat.mod_lt x hp.pos
  have j:=Nat.mod_lt y hp.pos
  have t:x%q+y%q=0 ∨ x%q+y%q=q := by
    rw [Nat.dvd_iff_mod_eq_zero] at w
    rcases lt_or_ge (x%q+y%q) q with h|h
    · rw [Nat.mod_eq_of_lt h] at w
      exact Or.inl w
    rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)] at w
    omega
  unfold paintQ at e
  unfold Nat.ModEq
  split_ifs at e <;> omega

theorem parabola (hp:q.Prime)
    (e:area x y z (paintQ q x) (paintQ q y) (paintQ q z)=0) :
    x≡y [MOD q] ∨ x≡z [MOD q] ∨ y≡z [MOD q] := by
  let : Fact q.Prime:=⟨hp⟩
  have E := congrArg (Int.cast (R:=ZMod q)) e
  simp only [area,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_zero,paint_mod] at E
  have prod: ((x:ZMod q)-y)*(x-z)*(y-z)=0:=by linear_combination -E
  simp only [mul_eq_zero,sub_eq_zero,ZMod.natCast_eq_natCast_iff] at prod
  exact or_assoc.mp prod

#print axioms paint_lock
#print axioms parabola
end Torus.Refine
