import TorusFiveRidgeExamples
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

def floorBits (q b:ℕ) := Nat.log 2 (q*q^b)
def early (q b:ℕ) := 5*2^floorBits q b ≤ 4*(q*q^b)
instance (q b:ℕ) : Decidable (early q b) := by unfold early;infer_instance

def start (q b:ℕ) := if early q b then 97 else 77
def spacing (q b:ℕ) := if early q b then floorBits q b + 1 else floorBits q b

theorem starts (q b:ℕ) : 77≤start q b ∧ start q b≤97 := by
  unfold start;split <;> decide

theorem margin (big:89≤q) (hb:2≤b) :
    100 ≤ q^b ∧ 100*(12*q+4) ≤ 77*q^b := by
  have H := Nat.pow_le_pow_right (by omega:0<q) hb
  have L := Nat.mul_le_mul_right q big
  rw [sq] at H
  omega

theorem upper_zone (big:89≤q) (h:early q b) (low:97*q^b < 100*p) (top:p+1≤q^b) :
    2^floorBits q b+(q+8)*q^b < (2*q+8)*(p+1) ∧ q*(p+1)≤2^(floorBits q b+1) := by
  constructor
  · have H := Nat.mul_le_mul_right (q^b) big
    have N := (Nat.mul_lt_mul_left (by omega:0<2*q+8)).mpr low
    unfold early at h
    nlinarith only [H,N,h]
  exact (Nat.mul_le_mul_left q top).trans (Nat.lt_pow_succ_log_self Nat.prime_two.one_lt _).le

theorem lower_zone (big:89≤q) (h:¬early q b) (pos:100≤q^b)
    (low:77*q^b < 100*p) (top:100*p≤79*q^b) :
    2^(floorBits q b-1)+(q+8)*q^b < (2*q+8)*(p+1) ∧ q*(p+1)≤2^floorBits q b := by
  have l : 1≤floorBits q b := Nat.log_pos Nat.prime_two.one_lt
    (by have := Nat.le_mul_of_pos_left (q^b) (by omega:0<q);omega)
  have f : 2^(floorBits q b-1)*2=2^floorBits q b := by
    rw [←pow_succ,Nat.sub_add_cancel l]
  constructor
  · have H := Nat.mul_le_mul_right (q^b) big
    have N := (Nat.mul_lt_mul_left (by omega:0<2*q+8)).mpr low
    have e : 2^floorBits q b ≤ q*q^b := Nat.pow_log_le_self _ (by positivity)
    nlinarith only [H,N,e,f]
  have N := Nat.mul_le_mul_left q (by omega: 5*(p+1)≤4*q^b)
  unfold early at h
  nlinarith only [N,h]

theorem zone (hp:p.Prime) (hq:q.Prime) (big:89≤q) (hb:2≤b)
    (low:start q b*q^b < 100*p) (top:100*p≤(start q b+2)*q^b) :
    IsLeast {M | SetPeriod (2*q*p) M} (p^2*(2^spacing q b*q^(b+2))) := by
  obtain ⟨pos,s⟩ := margin big hb
  obtain ⟨we,ee⟩ := starts q b
  have large : 12*q+4≤p := by have := Nat.mul_le_mul_right (q^b) we;omega
  have last : p+1≤q^b := by have := Nat.mul_le_mul_right (q^b) ee;rw [add_mul] at top;omega
  unfold start at low top
  unfold spacing
  split
  next h =>
    rw [ite_eq_left h] at low
    obtain ⟨a,c⟩ := upper_zone big h low last
    exact interval hp hq big large a c last
  next h =>
    rw [ite_eq_right h] at low top
    obtain ⟨a,c⟩ := lower_zone big h pos low top
    have l : 1≤floorBits q b := Nat.log_pos Nat.prime_two.one_lt
      (by have := Nat.le_mul_of_pos_left (q^b) hq.pos;omega)
    have e := Nat.sub_add_cancel l
    have f := interval hp hq big large a (by rw [e];exact c) last
    rwa [e] at f

#print axioms zone
end Torus.Duplex.Ridge
