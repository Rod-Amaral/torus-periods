import TorusFiveInterleaveMax
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w : ℕ} {u b c:ℤ}

theorem scaled_direction {X Y Z W:ℤ} (det:X*W=Y*Z) (h:8∣Y) (q:2∣Z)
    (low:4∣W) (high:¬8∣W) : 4∣X := by
  obtain ⟨v,rfl⟩:=low
  have div : (4:ℤ)*4∣X*(4*v) := by rw [det];exact (mul_dvd_mul h q : (8:ℤ)*2∣Y*Z)
  rw [mul_left_comm,mul_dvd_mul_iff_left (by decide:(4:ℤ)≠0)] at div
  have odd : ¬(2:ℤ)∣v := by omega
  have e : v≡1 [ZMOD 4] ∨ v≡-1 [ZMOD 4] := by simp only [Int.modEq_iff_dvd];omega
  rcases e with u|u
  · simpa only [mul_one] using (u.mul_left X).dvd_iff.mp div
  simpa only [mul_neg_one,dvd_neg] using (u.mul_left X).dvd_iff.mp div

theorem bit_level (ha:0<a) (lo:x%2=y%2) :
    (4:ℤ)∣(mark a 2 e y s).2-(mark a 2 e x r).2 ∧
    ((8:ℤ)∣(mark a 2 e y s).2-(mark a 2 e x r).2 ↔ r%2=s%2) := by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
  simp only [mark,add_sub_add_left_eq_sub,←mul_sub,flip lo]
  refine ⟨by omega,?_⟩
  have g : (2:ℤ) ∣ weave 2 a s (y/2)-weave 2 a r (x/2) ↔ r%2=s%2 := by
    refine ⟨read,fun eq => ?_⟩
    rw [flip eq];exact dvd_mul_right _ _
  omega

theorem side_step (ha:0<a) (hx:x<2^a) (hy:y<2^a) (lo:x%2=y%2) (far:x%2=z%2)
    (rs:r%2=s%2) (rw:r%2≠w%2)
    (h:Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (mark a 2 e x r) (mark a 2 e y s) (mark a 2 e z w)) :
    x/2%2=y/2%2 := by
  by_cases sm:a=1
  · rw [sm] at hx hy;omega
  obtain ⟨X,Y,Z,W,vx,vy,vz,vw,det⟩:=h
  have ht := pow_dvd_pow (2:ℤ) (by omega:3≤2*a-1)
  have bd := pow_dvd_pow (2:ℤ) (by omega:2≤a)
  have dy : (8:ℤ)∣Y := (vy.of_dvd ht).dvd_iff.mpr ((bit_level ha lo).2.mpr rs)
  have dz : (2:ℤ)∣Z := (vz.of_dvd ((by decide : (2:ℤ)∣4).trans bd)).dvd_iff.mpr
    ((mod_nat (p:=2) (k:=1)).mpr far)
  have cw := bit_level (e:=e) (r:=r) (s:=w) ha far
  have low : (4:ℤ)∣W := (vw.of_dvd ((by decide : (4:ℤ)∣8).trans ht)).dvd_iff.mpr cw.1
  have high : ¬(8:ℤ)∣W := fun q => rw (cw.2.mp ((vw.of_dvd ht).dvd_iff.mp q))
  have g : (4:ℤ)∣(y:ℤ)-x := (vx.of_dvd bd).dvd_iff.mp (scaled_direction det dy dz low high)
  omega

#print axioms side_step
end Torus.Interleave
