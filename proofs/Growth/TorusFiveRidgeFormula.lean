import TorusFiveRidgeCeiling
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

def widthBits (q p:ℕ) := Nat.clog 2 (q*(p+1))
def prefixBits (q p:ℕ) := Nat.clog q (p+1)
def window (q p:ℕ) := Short q p (widthBits q p - 1) (prefixBits q p)
def answer (q p:ℕ) := p^2 * (2^widthBits q p * q^(prefixBits q p+2))

theorem least (hp:p.Prime) (hq:q.Prime) (big:89≤q) (large:12*q+4≤p)
    (test:window q p) :
    IsLeast {M | SetPeriod (2*q*p) M} (answer q p) ∧
    ∀M, SetPeriod (2*q*p) M → answer q p∣M := by
  have g : 0<widthBits q p := Nat.clog_pos Nat.prime_two.one_lt
    (one_lt_mul_of_lt_of_le hq.one_lt (by omega))
  have e : widthBits q p-1+1=widthBits q p := Nat.sub_add_cancel g
  have h : q*(p+1)≤2^(widthBits q p-1+1) := by
    rw [e];exact Nat.le_pow_clog Nat.prime_two.one_lt _
  have s : p+1≤q^prefixBits q p := Nat.le_pow_clog hq.one_lt _
  have H := least_at hp hq big large test h s
  rw [e] at H
  exact H

theorem interval (hp:p.Prime) (hq:q.Prime) (big:89≤q) (large:12*q+4≤p)
    (lo:2^a+(q+8)*q^b<(2*q+8)*(p+1)) (hi:q*(p+1)≤2^(a+1)) (ub:p+1≤q^b) :
    IsLeast {M | SetPeriod (2*q*p) M} (p^2*(2^(a+1)*q^(b+2))) := by
  apply (least_at hp hq big large _ hi ub).1
  unfold Short
  have h := Nat.mul_le_mul_left (q+8) ub
  rw [Nat.mul_sub]
  rw [show (2*q+8)*(p+1)=q*(p+1)+(q+8)*(p+1) by ring] at lo
  omega

theorem band89a (hp:p.Prime) (l:5540≤p) (u:p≤5889) :
    IsLeast {M | SetPeriod (178*p) M} (p^2*(2^19*89^4)) :=
  interval (q:=89) (a:=18) (b:=2) hp (by decide) (by decide) (by omega)
    (by norm_num;omega) (by norm_num;omega) (by norm_num;omega)

theorem band89b (hp:p.Prime) (l:6949≤p) (u:p≤7920) :
    IsLeast {M | SetPeriod (178*p) M} (p^2*(2^20*89^4)) :=
  interval (q:=89) (a:=19) (b:=2) hp (by decide) (by decide) (by omega)
    (by norm_num;omega) (by norm_num;omega) (by norm_num;omega)

theorem band89c (hp:p.Prime) (l:548045≤p) (u:p≤704968) :
    IsLeast {M | SetPeriod (178*p) M} (p^2*(2^26*89^5)) :=
  interval (q:=89) (a:=25) (b:=3) hp (by decide) (by decide) (by omega)
    (by norm_num;omega) (by norm_num;omega) (by norm_num;omega)

#print axioms least
#print axioms interval
#print axioms band89a
#print axioms band89b
#print axioms band89c
end Torus.Duplex.Ridge
