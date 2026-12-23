import TorusFiveArborGroupExtend
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

theorem Group.apart (E:Group p a m d q) (am:a≤m) (L:m+d≤n)
    (Q:¬(q u).1≡(q v).1 [ZMOD (p:ℤ)^m]) (S:Gap p a d (q u) A):
    ¬Flat ((p:ℤ)^m) ((p:ℤ)^n) (q u) (q v) A:=by
  rintro ⟨X,Y,Z,W,hX,hY,hZ,hW,e⟩
  obtain ⟨j,J,R,T⟩:=S
  have K:¬(p:ℤ)^m ∣ X:=mt hX.dvd_iff.mp (mt Int.modEq_iff_dvd.mpr Q)
  obtain ⟨t,U,O⟩:=Chain.order_below K
  have H:a≤t:=by
    by_contra! h
    have B:=(hX.of_dvd (pow_dvd_pow _ (show a≤m by omega))).dvd_iff.mpr
      (Int.modEq_iff_dvd.mp (E.same u v))
    exact O.2 ((pow_dvd_pow _ h).trans B)
  have V:=(hX.of_dvd (pow_dvd_pow _ U.le)).dvd_iff.mp O.1
  have B:(p:ℤ)^j∣Z:=(hZ.of_dvd (pow_dvd_pow _ (by omega:j≤m))).dvd_iff.mpr R
  have C:¬(p:ℤ)^(j+d+1)∣W:=mt (hW.of_dvd (pow_dvd_pow _ (by omega:j+d+1≤n))).dvd_iff.mp T
  have dy:(p:ℤ)^(t+d+1)∣Y:=(hY.of_dvd (pow_dvd_pow _ (by omega:t+d+1≤n))).dvd_iff.mpr
    (Int.modEq_iff_dvd.mp (E.stable _ _ t H U (Int.modEq_iff_dvd.mpr V)))
  have P:(p:ℤ)^t*(p:ℤ)^(j+d+1)∣X*W:=by
    rw [e,←pow_add,show t+(j+d+1)=t+d+1+j by omega,pow_add _ (t+d+1)]
    exact mul_dvd_mul dy B
  obtain ⟨b,hb⟩:=O.1
  rw [hb,mul_assoc ((p:ℤ)^t) b] at P
  have G:=Int.dvd_of_mul_dvd_mul_left
    (pow_ne_zero t (Int.natCast_ne_zero.mpr (prime p).ne_zero)) P
  apply C
  apply (Nat.prime_iff_prime_int.mp (prime p)).pow_dvd_of_dvd_mul_left _ _ G
  intro K
  exact O.2 (by rw [hb,pow_succ];exact mul_dvd_mul_left _ K)

variable {x y t:Fin (p^k)}

theorem extend_ne (co:r.Coprime p) (xy:x≠y):
    ¬(extend r s p a D k g z i x).1≡(extend r s p a D k g z i y).1 [ZMOD (p:ℤ)^(a+k)]:=by
  intro Q
  simp only [Int.modEq_iff_dvd,extend,add_sub_add_left_eq_sub,←mul_sub] at Q
  rw [pow_add,mul_comm (r:ℤ),mul_assoc,Int.mul_dvd_mul_iff_left
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at Q
  have R:¬(p:ℤ)∣r:=by
    rw [Int.natCast_dvd_natCast]
    exact (prime p).coprime_iff_not_dvd.mp co.symm
  have K:=(Nat.prime_iff_prime_int.mp (prime p)).pow_dvd_of_dvd_mul_left _ R Q
  exact xy (Fin.ext ((mod_nat.mp K).eq_of_lt_of_lt x.isLt y.isLt))

#print axioms Group.apart
#print axioms extend_ne

end Torus.Compression
