import TorusFiveInterleaveHeight
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n : ℕ} {e g v : ℕ}

theorem read_x (l:k<a) (m:k≤t)
    (h:(2:ℤ)^(2*k+1) ∣ weave a t y s-weave a t x r) :
    (2:ℤ)^(k+1) ∣ (y:ℤ)-x := by
  cases a with
  | zero => omega
  | succ a =>
    obtain ⟨eq,u⟩ := next h
    exact merge eq (read_both m (by omega) u).2

theorem remove (h:(2:ℤ)^(n+1) ∣ (mark a t e z s).2-(mark a t e x r).2) :
    (2:ℤ)^n ∣ weave a t z s-weave a t x r := by
  simp only [mark,add_sub_add_left_eq_sub,←mul_sub,pow_succ',
    Int.mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)] at h
  exact h

theorem same_bit (h:joined a t e x y r g z s) (ha:0<a) (he:e<2) (hg:g<2)
    (stop:¬ (2:ℤ)^a ∣ (y:ℤ)-x) : e=g := by
  have b := height (k:=0) (v:=0) h ha (by simp) stop (by simp)
  simp only [mark,zero_add,mul_zero,add_zero,pow_one] at b
  have eq : (e:ℤ)≡g [ZMOD 2] := low.symm.trans ((Int.modEq_iff_dvd.mpr b).trans low)
  exact (mod_nat (p:=2) (k:=1) (x:=g) (y:=e) |>.mp
    (Int.modEq_iff_dvd.mp eq)).eq_of_lt_of_lt he hg

theorem recover (h:joined a t e x y r e z s) (k:ℕ) (l:k≤t)
    (dx:(2:ℤ)^k ∣ (y:ℤ)-x) (stop:¬ (2:ℤ)^a ∣ (y:ℤ)-x) :
    (2:ℤ)^k ∣ (z:ℤ)-x := by
  have lt:k<a := lt_of_not_ge (fun u => stop ((pow_dvd_pow _ u).trans dx))
  induction k with
  | zero => simp
  | succ k ih =>
    have dz := ih (by omega) ((pow_dvd_pow _ (Nat.le_succ k)).trans dx) (by omega)
    have val := height (k:=k) (v:=1) h lt dx stop dz
    exact read_x (by omega) (by omega) (remove val)

theorem restore_r (h:joined a t e x y r e z s)
    (lo:r<2^t) (hi:s<2^t)
    (dx:(2:ℤ)^t ∣ (y:ℤ)-x) (stop:¬ (2:ℤ)^a ∣ (y:ℤ)-x) : r=s := by
  have lt:t<a := lt_of_not_ge (fun u => stop ((pow_dvd_pow _ u).trans dx))
  have dz := recover h _ le_rfl dx stop
  have val := height (k:=t) (v:=0) h lt dx stop dz
  exact (mod_nat.mp (read_both lt.le le_rfl (remove val)).2).eq_of_lt_of_lt lo hi

#print axioms recover
#print axioms restore_r
end Torus.Interleave
