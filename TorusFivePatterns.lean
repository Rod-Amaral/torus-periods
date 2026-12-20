import TorusFiveSix

/-! Allowed arrangements of four or five occupied columns. -/
namespace Torus.Five
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {P : Plane} {x y z u v w : K}

theorem triple_test (xy : x ≠ y) (ux : u ≠ x) (uy : u ≠ y) (uv : u ≠ v)
    (e : (u-x)*(u-x)*(u-x)*(v-x) = (u-y)*(u-y)*(u-y)*(v-y)) : False := by
  have a : (u-x)^4 = 1 := ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr ux)
  have b : (u-y)^4 = 1 := ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr uy)
  apply mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr uv)
  linear_combination -(u-x)*(u-y)*e + (u-y)*(v-x)*a - (u-x)*(v-y)*b

theorem full_product {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    a*b*c*d = -1 := by
  let v : Fin 4 → K := fun i => [a,b,c,d].get i
  have nd : [a,b,c,d].Nodup := by simp [ab,ac,ad,bc,bd,cd]
  have m (i : Fin 4) : v i ∈ [a,b,c,d] := List.get_mem [a,b,c,d] i
  have nz (i) : v i ≠ 0 := by
    intro e
    have := m i
    rw [e] at this
    simp [ha.symm,hb.symm,hc.symm,hd.symm] at this
  have e := nonzero_prod (p:=5) (ι:=Fin 4) (by decide) v
    (List.nodup_iff_injective_get.mp nd) nz
  rw [Fin.prod_univ_four] at e
  exact e.trans (by decide +kernel)

theorem shift_product (xy : x ≠ y) (xz : x ≠ z) (xv : x ≠ v) (yz : y ≠ z)
    (yv : y ≠ v) (zv : z ≠ v) (ux : u ≠ x) (uy : u ≠ y) (uz : u ≠ z) (uv : u ≠ v) :
    (u-x)*(y-x)*(z-x)*(v-x) = -1 :=
  full_product (sub_ne_zero.mpr ux) (sub_ne_zero.mpr xy.symm) (sub_ne_zero.mpr xz.symm)
    (sub_ne_zero.mpr xv.symm) (by simpa using uy) (by simpa using uz) (by simpa using uv)
    (by simpa using yz) (by simpa using yv) (by simpa using zv)

theorem single_pair (xy : x ≠ y) (xz : x ≠ z) (xv : x ≠ v) (yz : y ≠ z)
    (yv : y ≠ v) (zv : z ≠ v) (ux : u ≠ x) (uy : u ≠ y) (uz : u ≠ z) (uv : u ≠ v)
    (e : (u-x)*(u-x)*(z-x)*(v-x) = (u-y)*(u-y)*(z-y)*(v-y)) :
    x+y = 2*u := by
  have a := shift_product xy xz xv yz yv zv ux uy uz uv
  have b := shift_product xy.symm yz yv xz xv zv uy ux uz uv
  linear_combination (y-x)*e - (u-x)*a - (u-y)*b

theorem single_test (xy : x ≠ y) (xz : x ≠ z) (xv : x ≠ v) (yz : y ≠ z)
    (yv : y ≠ v) (zv : z ≠ v) (ux : u ≠ x) (uy : u ≠ y) (uz : u ≠ z) (uv : u ≠ v)
    (e : (u-x)*(u-x)*(z-x)*(v-x) = (u-y)*(u-y)*(z-y)*(v-y))
    (d : (u-x)*(u-x)*(y-x)*(v-x) = (u-z)*(u-z)*(y-z)*(v-z)) : False :=
  yz (add_left_cancel ((single_pair xy xz xv yz yv zv ux uy uz uv e).trans
    (single_pair xz xy xv yz.symm zv yv ux uz uy uv d).symm))

theorem double_test (xy : x ≠ y) (xv : x ≠ v) (yv : y ≠ v)
    (ux : u ≠ x) (uy : u ≠ y) (uv : u ≠ v)
    (wx : w ≠ x) (wy : w ≠ y) (wu : w ≠ u) (wv : w ≠ v)
    (e : (u-x)*(u-x)*(v-x)*(v-x) = (u-y)*(u-y)*(v-y)*(v-y)) :
    x+y = 2*w := by
  have a := shift_product xy xv wx.symm yv wy.symm wv.symm ux uy uv wu.symm
  have b := shift_product xy.symm yv wy.symm xv wx.symm wv.symm uy ux uv wu.symm
  have q : (u-x)*(v-x)*(w-x) = -((u-y)*(v-y))*(w-y) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr xy.symm)
    linear_combination a - b
  have nz := mul_ne_zero (sub_ne_zero.mpr ux) (sub_ne_zero.mpr xv.symm)
  have m : ((u-x)*(v-x))^2 = ((u-y)*(v-y))^2 := by linear_combination e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp m with l|l
  · rw [← l] at q
    apply mul_left_cancel₀ nz
    linear_combination -q
  rw [← l] at q
  exact (xy (sub_right_inj.mp (mul_left_cancel₀ nz q))).elim

#print axioms single_test
#print axioms double_test
end Torus.Five
