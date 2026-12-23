import TorusFiveArborAntiBits
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}


namespace Opposite
variable {d₀ e h:ℕ} {A₀ B₀ C₀:Point}

variable {x y z:Item m p}

variable [Fact p.Prime]

theorem solo (M:2*m≤p) (I:x≠y) (J:x≠z) (K:y≠z) (L:x.1=y.1) (E:x.1=z.1)
    (H:Line p (p^2) (graph x) (graph y) (graph z)):False:=by
  have P {u v:Item m p} (R:u.1=v.1):(graph v).2≡(graph u).2 [ZMOD p]:=by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    change bottom p graph v=bottom p graph u
    rw [low_bit,low_bit,R]
  rw [pow_two,Torus.TwoRows.strip (prime p).pos (P L) (P E),plane_line (prime p)] at H
  change (first p graph y-first p graph x)*(top p graph z-top p graph x)=
    (top p graph y-top p graph x)*(first p graph z-first p graph x) at H
  rw [abscissa,abscissa,abscissa,high_bit M,high_bit M,high_bit M] at H
  have A:pos y≠pos x:=fun X=>I (Prod.ext L (col_inj X.symm))
  have B:pos z≠pos x:=fun X=>J (Prod.ext E (col_inj X.symm))
  have C:pos z≠pos y:=fun X=>K (Prod.ext (L.symm.trans E) (col_inj X.symm))
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr A) (sub_ne_zero.mpr B)) (sub_ne_zero.mpr C)
  unfold value at H
  rw [←L,←E] at H
  linear_combination H

theorem two (Q:1<q) (R:1<r) (G:q.Coprime r) (W:m=q*r)
    (M:2*m≤p) (I:x≠y) (J:x≠z) (K:y≠z) (L:x.1=y.1)
    (H:Line p (p^2) (graph x) (graph y) (graph z))
    (B:Line m (m^m*m^(2*p)) (side q r x) (side q r y) (side q r z)):False:=by
  by_cases E:x.1=z.1
  · exact solo M I J K L E H
  exact pair_special Q R G W I L E (agree M I L H) B

theorem rule (Q:1<q) (R:1<r) (G:q.Coprime r) (W:m=q*r)
    (M:2*m≤p) (I:x≠y) (J:x≠z) (K:y≠z)
    (H:Line p (p^2) (graph x) (graph y) (graph z))
    (B:Line m (m^m*m^(2*p)) (side q r x) (side q r y) (side q r z)):False:=by
  by_cases A:x.1=y.1
  · exact two Q R G W M I J K A H B
  by_cases D:x.1=z.1
  · exact two Q R G W M J I K.symm D (swap H) (swap B)
  by_cases E:y.1=z.1
  · exact two Q R G W M K I.symm J.symm E (rotate H) (rotate B)
  exact triple (dvd_mul_right _ _) A D E B

#print axioms rule

end Opposite

end Torus.Projection.Box.Copies.Secant
