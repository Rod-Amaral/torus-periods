import TorusFiveArborCopiesLower
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
namespace Build
variable {F:Fin 3×Fin p→Point}

theorem horizontal {x y z:Fin 2} {t u:ℕ} (X:x≠y) (T:t<2^b) (U:u<2^b)
    (H:Line 2 (2^b) (x.val,t) (y.val,t) (z.val,u)):t=u:=by
  obtain ⟨i,j,r,s,A,B,_,D⟩:=H
  change (y.val:ℤ)-x.val ≡ i*r [ZMOD 2] at A
  have P:¬ (2:ℤ)∣i:=by
    intro K
    have:=(A.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left K r)))
    rw [Int.modEq_zero_iff_dvd] at this
    exact X (Fin.ext (by omega))
  change (t:ℤ)-t ≡ i*s [ZMOD ↑(2^b:ℕ)] at B
  rw [sub_self,Nat.cast_pow,Nat.cast_ofNat] at B
  have L:=(Nat.prime_iff_prime_int.mp Nat.prime_two).pow_dvd_of_dvd_mul_left b P
    (Int.modEq_zero_iff_dvd.mp B.symm)
  have V:(↑(2^b:ℕ):ℤ)∣j*s:=by push_cast;exact dvd_mul_of_dvd_right L _
  have E:(u:ℤ)-t ≡ 0 [ZMOD ↑(2^b:ℕ)]:=D.trans (Int.modEq_zero_iff_dvd.mpr V)
  exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
    (Int.modEq_zero_iff_dvd.mp E))).eq_of_lt_of_lt T U

abbrev Id (p:ℕ):=Fin 2×Fin 2×Fin p

def tag (i:Id p):Fin 3:=⟨if i.2.1.val=0 then 0 else i.1.val+1,by split <;>omega⟩
def slot (i:Id p):Fin 3×Fin p:=(tag i,i.2.2)
def row (i:Id p):ℕ:=if i.2.1.val=0 then i.2.2.val+1 else 0
def aux (i:Id p):Point:=(i.1.val,row i)

omit [Fact p.Prime] in
theorem below (M:p<2^b) (i:Id p):row i<2^b:=by unfold row;split <;>omega

omit [Fact p.Prime] in
theorem clash {x y z:Id p} (M:p<2^b)
    (H:Line 2 (2^b) (aux x) (aux y) (aux z)) (R:row x=row y):x.1=y.1 ∨ row x=row z:=by
  by_cases D:x.1=y.1
  · exact Or.inl D
  unfold aux at H
  rw [R] at H
  have Q:=horizontal D (below M y) (below M z) H
  exact Or.inr (R.trans Q)

#print axioms clash

end Build

end Torus.Projection.Box.Copies.Secant
