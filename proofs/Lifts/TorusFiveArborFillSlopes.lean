import TorusFiveArborFillPlus
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


def Same (m:ℕ) (P Q:Point) :=
  P.1≡Q.1 [ZMOD m] ∧ P.2≡Q.2 [ZMOD m]

theorem Same.symm (U:Same m P Q) : Same m Q P := ⟨U.1.symm,U.2.symm⟩

theorem Same.trans {R:Point} (U:Same m P Q) (W:Same m Q R) : Same m P R :=
  ⟨U.1.trans W.1,U.2.trans W.2⟩

theorem Pass.move (A:Pass m t c P) (U:Same m P Q) : Pass m t c Q :=
  U.1.symm.trans (A.trans ((U.2.mul_left _).add_right _))

def Room (m d:ℕ) := ∀p:ℕ,p.Prime → p∣m → d<p

theorem room (H:Small m d) : Room m d:=by
  intro p P D
  have K:=H p P D
  exact lt_of_le_of_lt (by nlinarith : d≤d*d) K

theorem collide {i j:ℕ} (hm:0<m) (H:Room m d) (I:i<j) (J:j≤d)
    (A:Pass m i (P.1-i*P.2) Q) (B:Pass m j (P.1-j*P.2) Q) :
    Same m P Q :=by
  have cop:m.Coprime (j-i):=by
    apply Nat.coprime_of_dvd
    intro p hp P D
    have :=H _ hp P
    have :=Nat.le_of_dvd (by omega:j-i>0) D
    omega
  have K:((j-i:ℕ):ℤ)*P.2≡((j-i:ℕ):ℤ)*Q.2 [ZMOD m]:=by
    rw [Int.modEq_iff_dvd,Nat.cast_sub I.le]
    rw [Pass,Int.modEq_iff_dvd] at A B
    convert dvd_sub B A using 1
    ring
  have Y:P.2≡Q.2 [ZMOD m]:=by
    have T:=K.cancel_left_div_gcd (by exact_mod_cast hm)
    simpa [Int.gcd,cop.gcd_eq_one] using T
  refine ⟨?_,Y⟩
  have T:=((Y.mul_left (i:ℤ)).add_right (P.1-i*P.2)).trans (show Q.1≡_ [ZMOD m] from A).symm
  simpa only [add_sub_cancel] using T

end Torus.Projection.Energy.Fill
