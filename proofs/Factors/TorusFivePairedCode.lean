import TorusFivePairedGraphs

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

theorem eq_quad {u v w : ZMod p} {S : Finset (ZMod p)} (ht : 2<S.card)
    (e : ∀ i∈S, u*i^2+v*i+w=0) : u=0 ∧ v=0 ∧ w=0 := by
  obtain ⟨i,hi,j,hj,d,hd,ij,id,jd⟩ := two_lt_card.mp ht
  have pair (x y) (hx : x∈S) (hy : y∈S) (xy : x≠y) : u*(x+y)+v=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr xy)
    linear_combination e x hx - e y hy
  have U : u=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr jd)
    linear_combination pair i j hi hj ij - pair i d hi hd id
  have V := pair i j hi hj ij
  rw [U,zero_mul,zero_add] at V
  exact ⟨U,V,by simpa [U,V] using e i hi⟩

theorem Track.interp (u : Track B z F) (v : Track B z G) (odd : 2<p)
    {S : Finset (ZMod p)} (ht : 2<S.card) (e : ∀ i∈S, B.high (F i)=B.high (G i)) :
    ∀ i, B.high (F i)=B.high (G i) := by
  obtain ⟨u1,u2,u3,_,f⟩ := u.quadratic odd
  obtain ⟨v1,v2,v3,_,g⟩ := v.quadratic odd
  have diff (i) (hi : i∈S) : (u1-v1)*i^2+(u2-v2)*i+(u3-v3)=0 := by
    linear_combination e i hi - f i + g i
  obtain ⟨a1,a2,a3⟩ := eq_quad ht diff
  intro i
  rw [f,g,sub_eq_zero.mp a1,sub_eq_zero.mp a2,sub_eq_zero.mp a3]

#print axioms Track.interp
end Torus.Paired
