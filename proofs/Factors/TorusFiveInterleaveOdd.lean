import TorusFiveInterleaveLock
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n : ℕ} {e g v : ℕ} {w : ℕ}

def writeBit (p x r:ℕ) : ℕ → ℤ
  | 0 => encode p 1 r
  | t+1 => ↑(x%2)+(p:ℤ)*writeBit p (x/2) r t

def code (p t x r:ℕ) : Point := (r,writeBit p x r t)

def aligned (p t x y z r s w:ℕ) :=
  Flat ((p:ℤ)^1) ((p:ℤ)^(t+1)) (code p t x r) (code p t y s) (code p t z w)

theorem low_bit (p t x r:ℕ) : (code p (t+1) x r).2≡(↑(x%2):ℤ) [ZMOD p] := by
  simp only [code,writeBit]
  exact low

theorem agree (hp:p.Prime) (hr:r<p) (hs:s<p)
    (u:lockstep (t+1) x y z r s) (L:aligned p (t+1) x y z r s w)
    (eq:x%2=y%2) : x%2=z%2 := by
  obtain ⟨X,Y,Z,W,hx,hy,_,hw,e⟩ := L
  rw [pow_one] at hx
  have dv := dvd_pow_self (p:ℤ) (by omega : t+1+1≠0)
  have hy' := (hy.of_dvd dv).trans ((low_bit p t y s).sub (low_bit p t x r))
  have hw' := (hw.of_dvd dv).trans ((low_bit p t z w).sub (low_bit p t x r))
  rw [eq,sub_self] at hy'
  have d : X*W≡0 [ZMOD p] := by rw [e];simpa using hy'.mul_right Z
  have mul := d.symm.trans (hx.mul hw')
  have pay : (p:ℤ) ∣ ((s:ℤ)-r)*(↑(z%2)-(↑(x%2):ℤ)) := Int.modEq_zero_iff_dvd.mp mul.symm
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp pay with a|a
  · have rs : r≡s [MOD p] := by rwa [←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at a
    have dxy : (2:ℤ)^1 ∣ (y:ℤ)-x := (mod_nat (p:=2) (k:=1)).mpr eq
    exact mod_nat (p:=2) (k:=1) |>.mp (u (rs.eq_of_lt_of_lt hr hs) 1 (by omega) dxy).2
  rw [←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at a
  exact a.eq_of_lt_of_lt ((Nat.mod_lt _ (by decide : 0<2)).trans_le hp.two_le)
    ((Nat.mod_lt _ (by decide : 0<2)).trans_le hp.two_le)

theorem remove_bit (hp:p.Prime) (L:aligned p (t+1) x y z r s w)
    (h:x%2=y%2) (g:x%2=z%2) : aligned p t (x/2) (y/2) (z/2) r s w := by
  unfold aligned at L ⊢
  rw [pow_succ' (p:ℤ) (t+1), ← one_mul ((p:ℤ)^1)] at L
  apply shrink one_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero) L <;>
    simp [code,writeBit,←h,←g,mul_sub]

#print axioms agree
#print axioms remove_bit
end Torus.Interleave
