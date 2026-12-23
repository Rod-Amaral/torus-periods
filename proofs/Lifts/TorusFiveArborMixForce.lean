import TorusFiveArborMixReach
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ZMod p} {q j:ℕ} {U R:ZMod p→Point}

open Torus.TwoRows
variable {s:ℕ} {A B C:Point}

omit [Fact p.Prime] in
theorem line (X:B.1≡A.1 [ZMOD m])
    (K:∃i:ℤ,∃t:ℤ,B.2-A.2=(m*s:ℤ)*i ∧ i≡t*(C.2-A.2) [ZMOD (q^b:ℕ)]):
    Line m (q^b*s) A B C:=by
  obtain ⟨i,t,E,R⟩:=K
  refine ⟨m*s*t,1,C.1-A.1,C.2-A.2,?_,?_,by simp,by simp⟩
  · rw [Int.modEq_iff_dvd]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
      (Int.modEq_iff_dvd.mp X.symm)
  rw [E,mul_assoc _ t,Int.modEq_iff_dvd,←mul_sub,Nat.cast_mul]
  have L:=mul_dvd_mul (Int.modEq_iff_dvd.mp R) (dvd_mul_left (s:ℤ) m)
  rwa [mul_comm _ ((m:ℤ)*s)] at L

omit [Fact p.Prime] in
theorem force (Q:q.Prime) (X:B.1≡A.1 [ZMOD m])
    (H:B.2≡A.2 [ZMOD (q^j*(m*s):ℕ)])
    (R:¬Line m (q^b*s) A B C):C.2≡A.2 [ZMOD (q^(j+1):ℕ)]:=by
  by_contra Z
  let :Fact q.Prime:=⟨Q⟩
  obtain ⟨h,J,U,V⟩:=first_break (P:=fun l=>(q:ℤ)^l∣C.2-A.2) (b:=j+1)
    (by simp) (by rw [←Int.natCast_pow,←Int.modEq_iff_dvd];exact fun T=>Z T.symm)
  have K:=Int.modEq_iff_dvd.mp H.symm
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow] at K
  obtain ⟨i,I⟩:=K
  have B₁:(q:ℤ)^h∣(q:ℤ)^j*i:=dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) i
  obtain ⟨t,T⟩:=Torus.Compression.Pivot.ratio (p:=q) (h:=h) ⟨U,V⟩ B₁ b
  apply R
  apply line X
  exact ⟨(q:ℤ)^j*i,t,by rw [I];ring,by rwa [Nat.cast_pow]⟩

#print axioms force

end
end Torus.Mirror.Spin.Mixing
