import TorusFiveAxleInside
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

def stripes (z:ℕ→ℤ) (x:ℕ) := token 2 (z 1-z x)+token 2 (z 3-z x)

def SameCost (a:ℕ) (z:ℕ→ℤ) (x y:ℕ) :=
  (2:ℤ)^a ∣ (load (a+1) 2 bit z y:ℤ)-load (a+1) 2 bit z x

theorem BinaryFork.cost (h:BinaryFork a n z) (hx:x<2^(a+1)) :
    ∃ k:ℕ, load (a+2) 2 bit z (2*x)=2^a*(stripes z (2*x)+2*k) := by
  obtain ⟨k,d⟩:=h.inner 0 hx
  have g := load_step h.ok.lip (a+1) 2 bit (0:ZMod 2) x
  have st (j:ZMod 2) (y:ℕ) (hy:y<2^a) :
      (2:ℤ)^(2+1)∣z (put bit (put j y))-z (put bit (put j 0)) := h.steady bit j hy
  rw [cross_stable_pair (a:=a) (one_ne_zero:bit≠0) st,d,←mul_add,mul_left_comm 2 (2^a),←mul_add] at g
  simp only [put,ZMod.val_zero,ZMod.val_one,mul_zero,add_zero,zero_add] at g
  exact ⟨k,g⟩

theorem BinaryFork.compare (h:BinaryFork a n z)
    (b0:stripes z 0≤1) (b2:stripes z 2≤1) :
    SameCost (a+1) z 0 2 ↔ stripes z 0=stripes z 2 := by
  obtain ⟨k,p⟩ := h.cost (x:=0) (by positivity)
  obtain ⟨l,q⟩ := h.cost (x:=1) (Nat.one_lt_pow (Nat.succ_ne_zero a) (by decide))
  rw [mul_zero] at p
  rw [mul_one] at q
  rw [SameCost,p,q,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_sub,pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ (by decide:(2:ℤ)≠0))]
  omega

def Avoids (a:ℕ) (z u:ℕ→ℤ) :=
  ∀ x<2^a, ∀ y<2^a, ∀ t:ℕ, (t:ZMod 2)≠0 →
    partner 2 a 1 t z x y → ¬(4:ℤ)∣(t:ℤ)-u x

theorem Avoids.local_diff (g:Avoids (a+2) z u) (hx:x<2^(a+2)) (hy:y<2^(a+2))
    (ne:¬(2:ℤ)∣(y:ℤ)-x) (odd:¬(2:ℤ)∣u x) :
    ¬(8:ℤ) ∣ z y-z x-2*u x*((y:ℤ)-x) := by
  intro e
  have he : Exact 2 0 ((y:ℤ)-x) := ⟨by simp,ne⟩
  have hm : matchAt 2 1 0 bit ((y:ℤ)-x) (z y-z x) := by
    simp only [matchAt,Nat.cast_ofNat,pow_one,ZMod.val_one,Int.natCast_one,mul_one,
      Int.modEq_iff_dvd]
    have w : ¬(2:ℤ) ∣ u x*((y:ℤ)-x) := fun h =>
      (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd h |>.elim odd ne
    rw [mul_assoc] at e
    norm_num
    omega
  have count:=hits_class (a:=a+2) (by omega:0<a+2) he hm
  rw [←card_filter] at count
  obtain ⟨t,ht⟩:=card_pos.mp (by rw [count];decide)
  have f := (mem_filter.mp ht).2
  apply g x hx y hy t ((match_res (by omega:0<a+2) he hm f).symm ▸ one_ne_zero)
    ⟨by rintro rfl;exact ne (by simp),f⟩
  have q: (8:ℤ)∣ 2*t*((y:ℤ)-x)-(z y-z x) :=
    Int.modEq_iff_dvd.mp (f.of_dvd (pow_dvd_pow (2:ℤ) (by omega:3≤a+2+1)))
  have d : (4:ℤ) ∣ ((t:ℤ)-u x)*((y:ℤ)-x) := by
    rw [sub_mul]
    rw [mul_assoc] at q e
    omega
  have o : (y:ℤ)-x ≡ 1 [ZMOD 4] ∨ (y:ℤ)-x ≡ -1 [ZMOD 4] := by
    simp only [Int.modEq_iff_dvd];omega
  rcases o with o|o
  · simpa using (o.mul_left ((t:ℤ)-u x)).dvd_iff.mp d
  simpa only [mul_neg_one,dvd_neg] using (o.mul_left ((t:ℤ)-u x)).dvd_iff.mp d

#print axioms BinaryFork.compare
#print axioms Avoids.local_diff
end Torus.Pencil
