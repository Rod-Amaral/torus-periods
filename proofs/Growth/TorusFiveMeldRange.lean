import TorusFiveMeldSpan
namespace Torus.Duplex.Ridge.Meld
open Finset
variable {a b d m n k p q t j r l X Y C:ℕ}


theorem in_window (big:23≤q) (hb:2≤b) (l:start q b*q^b < 100*p)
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


end Torus.Duplex.Ridge.Meld
