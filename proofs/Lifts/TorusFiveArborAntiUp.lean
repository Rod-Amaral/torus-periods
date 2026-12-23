import TorusFiveArborAntiCollapse
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}


namespace Opposite
variable {d₀ e h:ℕ} {A₀ B₀ C₀:Point}

def high (d₀ q r n i:ℕ):ℕ:=d₀*q^i*r^(n-i)

theorem falls (L:a<b):((high d₀ q r n a:ℕ):ℤ)-high d₀ q r n b≡
    (↑(d₀*q^a:ℕ):ℤ)*(r^(n-a):ℕ) [ZMOD (d₀*q^a*q:ℕ)]:=by
  have E:d₀*q^a*q∣high d₀ q r n b:=by
    rw [mul_assoc,←pow_succ]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ L)) _
  rw [Int.modEq_iff_dvd,←Nat.cast_mul]
  change _∣(high d₀ q r n a:ℤ)-(high d₀ q r n a-high d₀ q r n b)
  rw [sub_sub_cancel]
  exact Int.natCast_dvd_natCast.mpr E

theorem down (Q:1<q) (G:q.Coprime r) (D:0<d₀)
    (X:A₀.2=high d₀ q r n a)
    (Y:B₀.2=high d₀ q r n b)
    (Z:C₀.2=high d₀ q r n k)
    (I:a<b) (J:a<k) (U:a<n)
    (H:Line (q*r) (d₀*(q*r)^n) A₀ B₀ C₀):B₀.1≡C₀.1 [ZMOD q]:=by
  have K:d₀*q^a*q∣d₀*(q*r)^n:=by
    rw [mul_assoc,←pow_succ,mul_pow]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left (pow_dvd_pow _ U) _)
  have T:Int.gcd (q:ℤ) (↑(r^(n-a):ℕ))=1:=by
    simpa [Int.gcd] using (G.pow_right (n-a)).gcd_eq_one
  exact collapse (dvd_mul_right _ _) K (by positivity) T
    (by rw [X,Y];exact falls I) (by rw [X,Z];exact falls J) H

theorem reverse (h:a≤n):high d₀ q r n a=high d₀ r q n (n-a):=by
  rw [high,high,Nat.sub_sub_self h]
  ring

theorem up (R:1<r) (G:q.Coprime r) (D:0<d₀)
    (X:A₀.2=high d₀ q r n a)
    (Y:B₀.2=high d₀ q r n b)
    (Z:C₀.2=high d₀ q r n k)
    (I:b<a) (J:k<a) (U:a<n)
    (H:Line (q*r) (d₀*(q*r)^n) A₀ B₀ C₀):B₀.1≡C₀.1 [ZMOD r]:=by
  rw [reverse U.le] at X
  rw [reverse (I.trans U).le] at Y
  rw [reverse (J.trans U).le] at Z
  rw [mul_comm q r] at H
  exact down R G.symm D X Y Z (by omega) (by omega) (by omega) H

#print axioms up

end Opposite

end Torus.Projection.Box.Copies.Secant
