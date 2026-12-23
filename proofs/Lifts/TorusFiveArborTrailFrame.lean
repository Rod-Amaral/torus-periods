import TorusFiveArborTrailStrong
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

open Torus.Chain.Canopy (Pairs pairing)
variable {f:ι→Point} {M N:ℕ} {S:Finset ι}


def Seen (M N p m:ℕ) (f:ι→Point) (E:Finset ι) (F G:ι→ℤ) :=
  ∃ (A U V:Point),(M:ℤ)∣(p:ℤ)^m*V.1 ∧ (N:ℤ)∣(p:ℤ)^m*V.2 ∧
    ∀i∈E, (f i).1 ≡ A.1+F i*U.1+G i*V.1 [ZMOD M] ∧
           (f i).2 ≡ A.2+F i*U.2+G i*V.2 [ZMOD N]

theorem coordinate {r₀:ι} {u v t c X Y A:ℤ} (T:(M:ℤ)∣(p:ℤ)^m*v)
    (I:X≡A+F w*u+G w*v [ZMOD M]) (J:Y≡A+F r₀*u+G r₀*v [ZMOD M])
    (W:On p m F G w t c) (R:On p m F G r₀ t c) :
    Y-X≡(F r₀-F w)*(u+t*v) [ZMOD M] := by
  apply (J.sub I).trans
  have B:G r₀-G w≡t*F r₀+c-(t*F w+c) [ZMOD (p:ℤ)^m]:=R.sub W
  have D: (G r₀-G w)*v≡(t*F r₀+c-(t*F w+c))*v [ZMOD (p:ℤ)^m*v]:=B.mul_right'
  convert (D.of_dvd T).add_left ((F r₀-F w)*u) using 1 <;>ring

theorem Seen.clear (B:Seen M N p m f E F G) (C:Cap M N f) :
    Clear p m F G E := by
  obtain ⟨A,U,V,X,Y,R⟩:=B
  intro i I j J l L ij il jl t c W P Q
  exact C _ _ _ ij il jl ⟨F j-F i,F l-F i,U.1+t*V.1,U.2+t*V.2,
    coordinate X (R i I).1 (R j J).1 W P,coordinate Y (R i I).2 (R j J).2 W P,
    coordinate X (R i I).1 (R l L).1 W Q,coordinate Y (R i I).2 (R l L).2 W Q⟩

def Direction (p m:ℕ) (F G:ι→ℤ) (i j:ι):Prop :=
  ∃k<m,Torus.Tree.Exact p k (G j-G i) ∧ (p:ℤ)^(k+1)∣F j-F i

theorem follow (A:∀i∈E,∀j∈E,¬Direction p m F G i j) :
    Follows p m F G E := by
  intro i I j J k K Z
  by_contra D
  obtain ⟨l,L,B⟩:=Torus.Chain.order_below D
  exact A i I j J ⟨l,by omega,B,(pow_dvd_pow _ (show l+1≤k by omega)).trans Z⟩

end Torus.Compression.Pivot.Majority.Rays.Fan
