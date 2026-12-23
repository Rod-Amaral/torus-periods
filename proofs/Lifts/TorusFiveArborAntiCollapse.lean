import TorusFiveArborMixUniform
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}


namespace Opposite
variable {d₀ e h:ℕ} {A₀ B₀ C₀:Point}

theorem collapse {u:ℤ} (M:r∣m) (N:d₀*r∣n) (D:0<d₀) (G:Int.gcd (r:ℤ) u=1)
    (X:A₀.2-B₀.2≡(d₀:ℤ)*u [ZMOD (d₀*r:ℕ)])
    (Y:A₀.2-C₀.2≡(d₀:ℤ)*u [ZMOD (d₀*r:ℕ)])
    (H:Line m n A₀ B₀ C₀):B₀.1≡C₀.1 [ZMOD r]:=by
  obtain ⟨i,j,x,y,I,J,L,K⟩:=H
  have P:Int.ModEq (↑(d₀*r:ℕ)) (i*y) (-(↑d₀*u)):=by
    exact (J.symm.of_dvd (Int.natCast_dvd_natCast.mpr N)).trans (by simpa using X.neg)
  have Q:Int.ModEq (↑(d₀*r:ℕ)) (j*y) (-(↑d₀*u)):=by
    exact (K.symm.of_dvd (Int.natCast_dvd_natCast.mpr N)).trans (by simpa using Y.neg)
  have R:(d₀:ℤ)*(u*i)≡(d₀:ℤ)*(u*j) [ZMOD (d₀:ℤ)*r]:=by
    rw [Nat.cast_mul] at P Q
    have B:=(Q.mul_left i).symm.trans (show i*(j*y)≡j*(-(↑d₀*u)) [ZMOD (d₀:ℤ)*r] by rw [mul_left_comm];exact P.mul_left j)
    convert B.neg using 1 <;>ring
  have T:=Int.modEq_iff_dvd.mp (Int.ModEq.mul_left_cancel' (by positivity:(d₀:ℤ)≠0) R)
  rw [←mul_sub] at T
  have E:i≡j [ZMOD r]:=Int.modEq_iff_dvd.mpr (Int.dvd_of_dvd_mul_right_of_gcd_one T G)
  have O:=(I.of_dvd (Int.natCast_dvd_natCast.mpr M)).trans ((E.mul_right x).trans
    (L.symm.of_dvd (Int.natCast_dvd_natCast.mpr M)))
  simpa using O.add_right A₀.1

theorem rotate (H:Line m n A₀ B₀ C₀):Line m n B₀ C₀ A₀:=Build.turn H
theorem swap (H:Line m n A₀ B₀ C₀):Line m n A₀ C₀ B₀:=by
  obtain ⟨i,j,x,y,I,J,L,K⟩:=H
  exact ⟨j,i,x,y,L,K,I,J⟩

#print axioms collapse

end Opposite

end Torus.Projection.Box.Copies.Secant
