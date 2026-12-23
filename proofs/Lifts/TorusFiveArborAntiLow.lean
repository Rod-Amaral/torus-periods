import TorusFiveArborAntiSmall
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}


namespace Opposite
variable {d₀ e h:ℕ} {A₀ B₀ C₀:Point}

variable {x y z:Item m p}

theorem bit (N:m^m∣n) (L:x.1.1≠y.1.1) (E:y.1.1=z.1.1)
    (H:Line m n (side q r x) (side q r y) (side q r z)):y.1=z.1:=by
  let d:ℤ:=(x.1.1.val:ℤ)-y.1.1.val
  have K:d=1 ∨ d= -1:=by unfold d;omega
  have G:Int.gcd (m:ℤ) d=1:=by rcases K with R|R <;>simp [R,Int.gcd]
  have B:1*m∣n:=by
    rw [one_mul]
    exact (dvd_pow_self m (by have:=x.1.2.isLt;omega:m≠0)).trans N
  refine same_column (q:=q) (r:=r) (collapse (dvd_refl m) B (by decide) G ?_ ?_ H) E
  · simpa only [one_mul,Nat.cast_one] using (one (q:=q) (r:=r) x).sub (one y)
  simpa only [one_mul,Nat.cast_one,d,E] using (one (q:=q) (r:=r) x).sub (one z)

theorem low (N:m^m∣n) (L:x.1.1=y.1.1) (E:y.1.1=z.1.1)
    (U:step x.1<step y.1) (V:step x.1<step z.1)
    (H:Line m n (side q r x) (side q r y) (side q r z)):y.1=z.1:=by
  have K:step x.1<m:=U.trans_le (by unfold step;split <;>omega)
  have D:0<m^step x.1:=by
    have M:0<m:=by omega
    positivity
  have B:m^step x.1*m∣n:=by rw [←pow_succ];exact (pow_dvd_pow _ K).trans N
  have T:=leading (q:=q) (r:=r) x K
  have R:=small (q:=q) (r:=r) y U
  have S:=small (q:=q) (r:=r) z V
  rw [Nat.succ_eq_add_one,pow_succ] at R S
  refine same_column (q:=q) (r:=r) (collapse (dvd_refl m) B D (u:=1) (by simp [Int.gcd]) ?_ ?_ H) E
  · simpa only [L,mul_one,add_sub_cancel_left] using T.sub R
  simpa only [L,E,mul_one,add_sub_cancel_left] using T.sub S

#print axioms bit
#print axioms low

end Opposite

end Torus.Projection.Box.Copies.Secant
