import TorusFiveInterleaveBits
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n : ℕ} {e g v : ℕ}

def mark (a t e x r:ℕ) : Point := (x,(e:ℤ)+2*weave a t x r)

theorem align (h:(2:ℤ)^k ∣ (y:ℤ)-x) :
    (2:ℤ)^(2*k+1) ∣ (mark a t e y r).2-(mark a t e x r).2 := by
  have g : (2:ℤ)^(2*k) ∣ encode 2 a y-encode 2 a x := by
    simpa [stride] using shared (p:=2) (a:=a) (k:=k) h
  simp only [mark,weave,add_sub_add_left_eq_sub,←mul_sub,add_sub_add_right_eq_sub,pow_succ']
  exact mul_dvd_mul_left _ g

def joined (a t e x y r g z s:ℕ) : Prop :=
  Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (mark a t e x r) (mark a t e y r) (mark a t g z s)

theorem height (h:joined a t e x y r g z s)
    (lt:k+v<a) (dx:(2:ℤ)^(k+v) ∣ (y:ℤ)-x) (stop:¬ (2:ℤ)^a ∣ (y:ℤ)-x)
    (dz:(2:ℤ)^k ∣ (z:ℤ)-x) :
    (2:ℤ)^(2*k+1+v) ∣ (mark a t g z s).2-(mark a t e x r).2 := by
  by_contra far
  obtain ⟨b,hb⟩ := (pow_dvd_pow (2:ℤ) (by omega : k≤k+v)).trans dx
  obtain ⟨c,hc⟩ := dz
  let A : Point := (0,(mark a t e x r).2)
  let B : Point := (b,(mark a t e y r).2)
  let C : Point := (c,(mark a t g z s).2)
  have cut : Flat ((2:ℤ)^(a-k)) ((2:ℤ)^(2*a-1)) A B C := by
    unfold joined at h
    have eq : (2:ℤ)^a=2^k*2^(a-k) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
    rw [eq,←one_mul ((2:ℤ)^(2*a-1))] at h
    apply shrink (pow_ne_zero k (by decide : (2:ℤ)≠0)) one_ne_zero h
    · simpa only [mark,A,B,sub_zero] using hb
    · simp [A,B]
    · simpa only [mark,A,C,sub_zero] using hc
    simp [A,C]
  have lift (i:ℕ) : (2:ℤ)^i ∣ B.1-A.1 ↔ (2:ℤ)^(k+i) ∣ (y:ℤ)-x := by
    simp only [A,B,sub_zero,hb,pow_add]
    exact (mul_dvd_mul_iff_left (pow_ne_zero k (by decide : (2:ℤ)≠0))).symm
  have last : ¬ (2:ℤ)^(a-k) ∣ B.1-A.1 := by
    rw [lift,Nat.add_sub_of_le (by omega)];exact stop
  refine exclude (s:=v) (T:=2*k+1+v) Nat.prime_two (by omega) (by omega)
    ((lift _).mpr dx) last (C:=C) far ?_ cut
  intro i hi gi w
  refine ⟨by omega,?_⟩
  have q : (2:ℤ)^(2*(k+i)+1) ∣ B.2-A.2 := align ((lift _).mp w)
  exact (pow_dvd_pow (2:ℤ) (by omega : i+(2*k+1+v)≤2*(k+i)+1)).trans q

#print axioms height
end Torus.Interleave
