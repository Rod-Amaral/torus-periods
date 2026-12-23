import TorusFiveArborAntiSide
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}


namespace Opposite
variable {d₀ e h:ℕ} {A₀ B₀ C₀:Point}

variable {x y z:Item m p}

theorem small (x:Item m p) (L:h≤step x.1):
    (side q r x).2≡(x.1.1.val:ℤ) [ZMOD (m^h:ℕ)]:=by
  change (height q r x:ℤ)≡_ [ZMOD _]
  rw [Int.natCast_modEq_iff,Nat.ModEq.comm,Nat.modEq_iff_dvd' (by unfold height;omega)]
  unfold height
  rw [add_assoc,Nat.add_sub_cancel_left]
  have K:h≤m:=by unfold step at L;split at L <;>omega
  apply dvd_add
  · split
    · exact dvd_zero _
    next V=>exact pow_dvd_pow _ (by simpa [step,V] using L)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ K) _) _

theorem leading (x:Item m p) (L:step x.1<m):
    (side q r x).2≡(x.1.1.val:ℤ)+↑(m^step x.1:ℕ) [ZMOD (m^step x.1*m:ℕ)]:=by
  have K:¬x.1.2.val<2:=by intro E;simp [step,E] at L
  change (height q r x:ℤ)≡_ [ZMOD _]
  rw [←Nat.cast_add,Int.natCast_modEq_iff,height,ite_eq_right K,←pow_succ]
  have E:step x.1=x.1.2.val:=ite_eq_right K
  rw [E] at L ⊢
  have S:m^(x.1.2.val+1)∣high (m^m) q r (2*p) (number x):=dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (pow_dvd_pow _ L) _) _
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr S).add_left (x.1.1.val+m^x.1.2.val)

theorem one (x:Item m p):(side q r x).2≡(x.1.1.val:ℤ) [ZMOD m]:=by
  have L:1≤step x.1:=by unfold step;split <;>omega
  simpa only [pow_one] using small (q:=q) (r:=r) x L

theorem same_column (E:(side q r y).1≡(side q r z).1 [ZMOD m]) (H:y.1.1=z.1.1):
    y.1=z.1:=Prod.ext H (Fin.ext ((Int.natCast_modEq_iff.mp E).eq_of_lt_of_lt
      y.1.2.isLt z.1.2.isLt))

#print axioms leading

end Opposite

end Torus.Projection.Box.Copies.Secant
