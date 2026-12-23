import TorusFiveArborBoxApart
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

variable {l:ι}

theorem inv_mod {y:ℤ} (A:Nat.Coprime m y.natAbs):∃w:ℤ,y*w ≡ 1 [ZMOD m]:=by
  refine ⟨y.gcdA m,?_⟩
  have E:y.gcd m=1:=by simpa only [Int.gcd,Int.natAbs_natCast] using A.symm.gcd_eq_one
  have K:=Int.gcd_eq_gcd_ab y m
  rw [E,Nat.cast_one] at K
  rw [Int.modEq_iff_dvd,K,add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem on_tilt (hm:0<m) (D:m∣n) (A:Apart m f i j)
    (H:Line m n (f i) (f j) (f l)):
    ∃t c:ℤ,∀x:ι,x=i ∨ x=j ∨ x=l → (f x).1 ≡ t*(f x).2+c [ZMOD m]:=by
  obtain ⟨w,W⟩:=inv_mod ((apart_iff hm).mp A)
  obtain ⟨r,s,u,v,X,Y,U,Z⟩:=H
  have d:=Int.natCast_dvd_natCast.mpr D
  have K:r*v*w ≡ 1 [ZMOD m]:=((Y.of_dvd d).symm.mul_right w).trans W
  let t:=r*w*u
  have T:t*v ≡ u [ZMOD m]:=by
    convert K.mul_right u using 1
    · unfold t;ring
    ring
  have E (x:ι) (a:ℤ) (B:(f x).1-(f i).1 ≡ a*u [ZMOD m])
      (C:(f x).2-(f i).2 ≡ a*v [ZMOD n]):
      (f x).1 ≡ t*(f x).2+((f i).1-t*(f i).2) [ZMOD m]:=by
    have L:t*((f x).2-(f i).2) ≡ a*u [ZMOD m]:=by
      apply ((C.of_dvd d).mul_left t).trans
      rw [mul_left_comm]
      exact T.mul_left a
    convert (B.trans L.symm).add_right (f i).1 using 1 <;> ring
  refine ⟨t,(f i).1-t*(f i).2,?_⟩
  rintro x (rfl|rfl|rfl)
  · simp
  · exact E _ r X Y
  exact E _ s U Z

theorem no_cut (hm:0<m) (D:m∣n) (A:Apart m f i j) (W:Sheet m f V)
    (I:i∈V) (B:l∈V) (ne:i≠l):¬Line m n (f i) (f j) (f l):=by
  intro L
  obtain ⟨t,c,H⟩:=on_tilt hm D A L
  have K:=(all_choices hm).mpr W t c
  exact ne (card_le_one.mp K.le i (mem_filter.mpr ⟨I,H i (.inl rfl)⟩)
    l (mem_filter.mpr ⟨B,H l (.inr (.inr rfl))⟩))

#print axioms on_tilt

end Box

end Torus.Projection
