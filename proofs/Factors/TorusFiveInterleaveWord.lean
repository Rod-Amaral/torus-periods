import TorusFiveInterleaveFull
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w : ℕ} {f:ℕ → ℤ}

def expand (p x:ℕ) (u:ℤ) : ℕ → ℤ
  | 0 => u
  | t+1 => ↑(x%2)+(p:ℤ)*expand p (x/2) u t

def word (p t x r:ℕ) (f:ℕ→ℤ) : Point := (r,expand p x (f r) t)

def lineWord (p n t x y z r s w:ℕ) (f:ℕ→ℤ) :=
  Flat (↑p) ((p:ℤ)^t*n) (word p t x r f) (word p t y s f) (word p t z w f)

theorem low_word (p t x r:ℕ) (f:ℕ→ℤ) :
    (word p (t+1) x r f).2≡(↑(x%2):ℤ) [ZMOD p] := by
  simp only [word,expand]
  exact low

theorem force (hr:r<p) (hs:s<p)
    (L:lineWord p n (t+1) x y z r s w f)
    (eq:x%2=y%2) (ne:x%2≠z%2) : r=s := by
  obtain ⟨X,Y,Z,W,hx,hy,_,hw,e⟩ := L
  have dv := dvd_mul_of_dvd_left (dvd_pow_self (p:ℤ) (Nat.succ_ne_zero t)) (n:ℤ)
  have hy' := (hy.of_dvd dv).trans ((low_word p t y s f).sub (low_word p t x r f))
  have hw' := (hw.of_dvd dv).trans ((low_word p t z w f).sub (low_word p t x r f))
  rw [eq,sub_self] at hy'
  have d : X*W≡0 [ZMOD p] := by rw [e];simpa using hy'.mul_right Z
  have mul := d.symm.trans (hx.mul hw')
  have pay : (p:ℤ) ∣ ((s:ℤ)-r)*(↑(z%2)-(↑(x%2):ℤ)) := Int.modEq_zero_iff_dvd.mp mul.symm
  have a : (p:ℤ) ∣ (s:ℤ)-r := by
    rcases (show (↑(z%2):ℤ)-↑(x%2)=1 ∨ (↑(z%2):ℤ)-↑(x%2) = -1 by omega) with u|u <;>
      rw [u] at pay <;> simpa only [mul_one,mul_neg_one,dvd_neg] using pay
  have rs : r≡s [MOD p] := by rwa [←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at a
  exact rs.eq_of_lt_of_lt hr hs

theorem shed (hp:0<p) (L:lineWord p n (t+1) x y z r s w f)
    (h:x%2=y%2) (g:x%2=z%2) : lineWord p n t (x/2) (y/2) (z/2) r s w f := by
  unfold lineWord at L ⊢
  rw [pow_succ', mul_assoc] at L
  apply shrink one_ne_zero (show (p:ℤ)≠0 by positivity) _ (A:=word p (t+1) x r f)
    (B:=word p (t+1) y s f) (C:=word p (t+1) z w f)
  all_goals first | simpa only [one_mul] using L | simp [word,expand,←h,←g,mul_sub]

#print axioms force
#print axioms shed
end Torus.Interleave
