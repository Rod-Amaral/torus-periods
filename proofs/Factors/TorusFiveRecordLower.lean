import TorusFiveRecordPrime
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
variable {k a u x b:ℕ}

theorem in_range (hm:0<m) (hs:4096*m^2≤N) :
    ∃ p:ℕ,p.Prime ∧ 12*m+4≤p ∧ N<32*(m*p) ∧ m*p≤N ∧ N<p^2 := by
  have sm : 4096*m≤N/m := (Nat.le_div_iff_mul_le hm).mpr
    (by rw [mul_assoc,←pow_two];exact hs)
  have size : 4096≤N/m := le_trans (Nat.le_mul_of_pos_right _ hm) sm
  have k := Nat.log_mono_right (b:=4) (show 4^6≤N/m from size)
  rw [Nat.log_pow (by decide)] at k
  obtain ⟨p,hp,lo,hi⟩ := octave k
  have gap := Nat.lt_pow_succ_log_self (by decide:1<4) (N/m)
  rw [Nat.succ_eq_add_one,pow_succ] at gap
  have r : N<32*p*m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
  have l : 12*m+4≤p := by omega
  have f : 32*m≤p := by omega
  rw [mul_right_comm] at r
  exact ⟨p,hp,l,by rwa [←mul_assoc],
    (Nat.mul_le_mul_left m (hi.trans (Nat.pow_log_le_self _ (by omega)))).trans (Nat.mul_div_le _ _),
    r.trans_le (by rw [pow_two];exact Nat.mul_le_mul_right _ f)⟩

def bandEnd (k:ℕ) := (4*k)^(4*k)

theorem wide_room (hk:4≤k) (size:m≤(4*k^2)^k) : 4096*m^2 ≤ bandEnd k := by
  have l : 4096≤16^k := le_trans (by decide:4096≤16^4) (Nat.pow_le_pow_right (by decide) hk)
  apply (Nat.mul_le_mul l (Nat.pow_le_pow_left size 2)).trans
  unfold bandEnd
  rw [←pow_mul,mul_comm k 2,pow_mul,←mul_pow,pow_mul]
  exact Nat.pow_le_pow_left (by ring_nf;omega) _

theorem long_in_every_range (hk:4≤k) (hs:bandEnd k≤N) :
    ∃ x:ℕ, 1<x ∧ N<32*x ∧ x≤N ∧ N^(k+2)<(exactFormula x)^2 := by
  obtain ⟨m,hm,sz,count⟩ := seed (show 2≤k by omega)
  obtain ⟨p,hp,f,lo,hi,p2⟩ := in_range hm ((wide_room hk sz).trans hs)
  have g := (Extension.growth_all hm hp f).1
  refine ⟨m*p,hp.one_lt.trans_le (Nat.le_mul_of_pos_left _ hm),lo,hi,?_⟩
  have big := Nat.pow_lt_pow_left p2 (by omega : k+2≠0)
  rw [←pow_mul,mul_comm 2,pow_mul] at big
  exact big.trans_le (Nat.pow_le_pow_left ((Nat.pow_le_pow_right hp.pos
    (by omega:k+2≤2+m.primeFactors.card)).trans g) _)

#print axioms long_in_every_range
end Torus.Distribution
