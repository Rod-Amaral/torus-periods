import TorusFiveInterleaveMax
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w : ℕ} {u b c:ℤ}

def coded (p t x r:ℕ) (u:ℤ) : Point := (r,expand p x u t)

def jointly (p t x y z r s w:ℕ) (u b c:ℤ) :=
  Flat (↑p) ((p:ℤ)^(t+1)) (coded p t x r u) (coded p t y s b) (coded p t z w c)

theorem low_coded (p t x r:ℕ) (u:ℤ) :
    (coded p (t+1) x r u).2≡(↑(x%2):ℤ) [ZMOD p] := by
  simp only [coded,expand]
  exact low

theorem shared_digit (hr:r<p) (hs:s<p)
    (L:jointly p (t+1) x y z r s w u b c)
    (eq:x%2=y%2) (ne:x%2≠z%2) : r=s := by
  obtain ⟨X,Y,Z,W,hx,hy,_,hw,e⟩ := L
  have dv := dvd_pow_self (p:ℤ) (Nat.succ_ne_zero (t+1))
  have hy' := (hy.of_dvd dv).trans ((low_coded p t y s b).sub (low_coded p t x r u))
  have hw' := (hw.of_dvd dv).trans ((low_coded p t z w c).sub (low_coded p t x r u))
  rw [eq,sub_self] at hy'
  have d : X*W≡0 [ZMOD p] := by rw [e];simpa using hy'.mul_right Z
  have mul := d.symm.trans (hx.mul hw')
  have pay : (p:ℤ) ∣ ((s:ℤ)-r)*(↑(z%2)-(↑(x%2):ℤ)) := Int.modEq_zero_iff_dvd.mp mul.symm
  have a : (p:ℤ) ∣ (s:ℤ)-r := by
    rcases (show (↑(z%2):ℤ)-↑(x%2)=1 ∨ (↑(z%2):ℤ)-↑(x%2) = -1 by omega) with j|j <;>
      rw [j] at pay <;> simpa only [mul_one,mul_neg_one,dvd_neg] using pay
  have rs : r≡s [MOD p] := by rwa [←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at a
  exact rs.eq_of_lt_of_lt hr hs

theorem decode (hp:0<p) (hr:r<p) (hs:s<p) (hw:w<p)
    (U:lockstep (k+1) x y z r s) (V:lockstep (k+1) y z x s w) (W:lockstep (k+1) z x y w r)
    (L:jointly p (t+1) x y z r s w u b c) :
    x%2=y%2 ∧ x%2=z%2 ∧ jointly p t (x/2) (y/2) (z/2) r s w u b c := by
  have one {r s w x y z:ℕ} {u b c:ℤ} (hr:r<p) (hs:s<p)
      (G:lockstep (k+1) x y z r s) (J:jointly p (t+1) x y z r s w u b c)
      (eq:x%2=y%2) : x%2=z%2 := by
    by_contra ne
    have dxy : (2:ℤ)^1 ∣ (y:ℤ)-x := (mod_nat (p:=2) (k:=1)).mpr eq
    exact ne ((mod_nat (p:=2) (k:=1)).mp (G (shared_digit hr hs J eq ne) 1 (by omega) dxy).2)
  have f1:=one hr hs U L
  have f2:=one hs hw V (u:=b) (b:=c) (c:=u) (Flat.rotate L)
  have f3:=one hw hr W (u:=c) (b:=u) (c:=b) (Flat.rotate (Flat.rotate L))
  have h : x%2=y%2 := by omega
  have g:=f1 h
  refine ⟨h,g,?_⟩
  unfold jointly at L ⊢
  rw [pow_succ' (p:ℤ) (t+1)] at L
  conv at L => arg 1;rw [←one_mul (p:ℤ)]
  apply shrink one_ne_zero (show (p:ℤ)≠0 by positivity) L <;> simp [coded,expand,←h,←g,mul_sub]

theorem final_test (L:jointly p 0 x y z r s w u b c) :
    (p:ℤ)∣((s:ℤ)-r)*(c-u)-(b-u)*((w:ℤ)-r) := by
  obtain ⟨X,Y,Z,W,hx,hy,hz,hw,m⟩:=L
  rw [pow_one] at hy hw
  have d:=hx.mul hw
  rw [m] at d
  exact Int.modEq_iff_dvd.mp ((hy.mul hz).symm.trans d)

#print axioms decode
#print axioms final_test
end Torus.Interleave
