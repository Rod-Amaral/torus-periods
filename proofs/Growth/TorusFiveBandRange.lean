import TorusFiveRidgeSpan
namespace Torus.Duplex.Density
open Finset
variable {a b d m n k p q t j r l X Y C:ℕ}

open Ridge

theorem in_window (big:89≤q) (hb:2≤b) (l:start q b*q^b < 100*p)
    (u:100*p≤(start q b+2)*q^b) : 12*q+4≤p ∧ window q p := by
  obtain ⟨pos,s⟩ := margin big hb
  obtain ⟨we,ee⟩ := starts q b
  have large : 12*q+4≤p := by have := Nat.mul_le_mul_right (q^b) we;omega
  have last : p+1≤q^b := by have := Nat.mul_le_mul_right (q^b) ee;rw [add_mul] at u;omega
  have B : prefixBits q p ≤ b := (Nat.clog_le_iff_le_pow (by omega:1<q)).mpr last
  have cost : (q+8)*(q^prefixBits q p-(p+1)) ≤ (q+8)*q^b-(q+8)*(p+1) := by
    rw [←Nat.mul_sub]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) B) _)
  have disc (a:ℕ) (lo:2^a+(q+8)*q^b<(2*q+8)*(p+1)) (hi:q*(p+1)≤2^(a+1)) :
      window q p := by
    have e : widthBits q p≤a+1 := (Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr hi
    have step := Nat.pow_le_pow_right Nat.prime_two.pos (by omega:widthBits q p-1≤a)
    have pl := Nat.mul_le_mul_left (q+8) last
    rw [show (2*q+8)*(p+1)=q*(p+1)+(q+8)*(p+1) by ring] at lo
    unfold window Short
    omega
  refine ⟨large,?_⟩
  unfold start at l u
  by_cases h:early q b
  · rw [ite_eq_left h] at l
    obtain ⟨v,w⟩ := upper_zone big h l last
    exact disc _ v w
  rw [ite_eq_right h] at l u
  obtain ⟨v,w⟩ := lower_zone big h pos l u
  exact disc _ v (w.trans (Nat.pow_le_pow_right Nat.prime_two.pos (by omega)))

def GoodThree (b a:ℕ) := 3*3^b≤2*2^a ∧ 5*2^a≤9*3^b

theorem cover (b:ℕ) : ∃ j≤4,∃ a,GoodThree (b+j) a := by
  let r := Nat.log 2 (3^b)
  have x : 2^r≤3^b := Nat.pow_log_le_self _ (by positivity)
  have y : 3^b < 2^r*2 := by rw [←pow_succ];exact Nat.lt_pow_succ_log_self Nat.prime_two.one_lt _
  by_cases p:4*2^r≤3*3^b
  · by_cases s:16*2^r≤9*3^b
    · exact ⟨4,le_rfl,r+8,by unfold GoodThree; rw [pow_add,pow_add];norm_num;omega⟩
    by_cases v:40*2^r≤27*3^b
    · exact ⟨1,by decide,r+3,by unfold GoodThree; rw [pow_add,pow_add];norm_num;omega⟩
    exact ⟨3,by decide,r+6,by unfold GoodThree; rw [pow_add,pow_add];norm_num;omega⟩
  by_cases s:10*2^r≤9*3^b
  · exact ⟨0,by decide,r+1,by unfold GoodThree;rw [Nat.add_zero,pow_succ];omega⟩
  exact ⟨2,by decide,r+4,by unfold GoodThree;rw [pow_add,pow_add];norm_num;omega⟩

theorem in_three (b2:2≤b) (g:GoodThree b a) (l:99*3^b<100*p) (u:p+1≤3^b) :
    Fair.tight p ∧ 3*(p+1)≤2*2^lo p := by
  have pos := Nat.pow_le_pow_right (by decide:0<3) b2
  obtain ⟨h,s⟩ := g
  have k : lo p ≤ a := (Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr (by omega)
  have m : mid p ≤ b := (Nat.clog_le_iff_le_pow Nat.prime_three.one_lt).mpr u
  constructor
  · have := Nat.pow_le_pow_right Nat.prime_two.pos k
    have := Nat.pow_le_pow_right Nat.prime_three.pos m
    unfold Fair.tight
    omega
  have e : lo p=a := by
    by_contra n
    have low := Nat.pow_le_pow_right Nat.prime_two.pos (by omega:lo p+1≤a)
    rw [pow_succ] at low
    have := west_bound p
    omega
  rw [e];omega

#print axioms in_window
#print axioms cover
#print axioms in_three
end Torus.Duplex.Density
