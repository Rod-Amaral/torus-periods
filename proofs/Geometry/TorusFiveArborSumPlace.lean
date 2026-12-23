import TorusFiveArborSumReduce
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

def Coord (p a n:ℕ) (A B C:Point) (U V:ℤ):Prop:=
  C.1-A.1=U*(B.1-A.1)+(p:ℤ)^a*V ∧ C.2-A.2≡U*(B.2-A.2) [ZMOD (p:ℤ)^n]

def Place (p a n:ℕ) (A B C:Point) (α:ZMod p):Prop:=
  ∃U V:ℤ,Coord p a n A B C U V ∧ (U:ZMod p)=α

theorem place (G:Gap p a d A B)
    (Q:C.1-A.1≡W*(B.1-A.1) [ZMOD (p:ℤ)^a])
    (R:C.2-A.2≡W*(B.2-A.2) [ZMOD (p:ℤ)^(a+d)])
    (T:Copy p a d C C₁) (n:ℕ):Place p a n A B C₁ W:=by
  obtain ⟨j,J,X,Y⟩:=G
  obtain ⟨h,H,L⟩:=order_below Y
  have P:=(T.1.symm.sub_right A.1).trans Q
  have V:=(T.2.symm.sub_right A.2).trans R
  obtain ⟨u,M⟩:=ratio L ((V.of_dvd (pow_dvd_pow _ (show h≤a+d by omega))).dvd_iff.mpr
    (dvd_mul_of_dvd_right L.1 _)) (a+d+n)
  have D:=(M.symm.of_dvd (pow_dvd_pow _ (Nat.le_add_right (a+d) n))).trans V
  have E:=Int.modEq_iff_dvd.mp D
  rw [←sub_mul] at E
  have B₀:(p:ℤ)^(a-j)∣W-u:=remove L
    ((pow_dvd_pow _ (show a-j+h≤a+d by omega)).trans E)
  have I:(p:ℤ)^a∣(W-u)*(B.1-A.1):=by
    simpa only [←pow_add,Nat.sub_add_cancel J.le] using mul_dvd_mul B₀ X
  rw [sub_mul] at I
  obtain ⟨v,F⟩:=Int.modEq_iff_dvd.mp (P.trans (Int.modEq_iff_dvd.mpr I).symm).symm
  refine ⟨u,v,⟨by linear_combination F,M.of_dvd (pow_dvd_pow _ (by omega))⟩,?_⟩
  rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
  exact dvd_trans (show (p:ℤ)∣(p:ℤ)^(a-j) from dvd_pow_self _ (by omega)) B₀

omit [Fact p.Prime] in
theorem Coord.project (T:Coord p a n A B C U V)
    (L:V≡W*U+Z [ZMOD (p:ℤ)^k]):
    C.1-A.1≡U*(B.1-A.1+(p:ℤ)^a*W)+(p:ℤ)^a*Z [ZMOD (p:ℤ)^(a+k)]:=by
  rw [T.1,pow_add]
  convert (L.mul_left' (c:=(p:ℤ)^a)).add_left (U*(B.1-A.1)) using 1
  ring

#print axioms place

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
