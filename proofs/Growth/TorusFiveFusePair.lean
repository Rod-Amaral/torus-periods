import TorusFiveFuseFront
namespace Torus.Pencil.Fuse
open Finset

open Torus.Tree
variable {z:ℕ→ℤ} {p q:ℤ} {a b i j k l u v w r:K} {x y d h:ℕ}

namespace Group
variable (G:Group z a p)

theorem first3 (s:Bool) (n:k≠i) (eq:G.e k l=G.e i j+r*(k-i)) :
    3≤power z (G.point i j false) (G.point k l s) 3 r:=by
  refine earns (h:=1)
    (Y:=((G.e k l).val:ℤ)-(G.e i j).val+3*(G.f k l).val-3*(G.f i j).val+
      9*G.tail k l s-9*G.tail i j false)
    (by decide) (G.x1 _ _ _ _ _ _) ?_ ?_ ?_
  · simpa [show (3:K)=0 by decide,show (9:K)=0 by decide] using sub_ne_zero.mpr n
  · rw [G.read,G.read];ring
  · simpa [show (3:K)=0 by decide,show (9:K)=0 by decide] using sub_eq_iff_eq_add'.mpr eq

theorem second3 (s:Bool) (n:l≠j) (e:G.e i l=G.e i j)
    (eq:G.f i l=G.f i j+r*(l-j)) :
    9≤power z (G.point i j false) (G.point i l s) 3 r:=by
  refine earns (h:=2)
    (Y:=((G.f i l).val:ℤ)-(G.f i j).val+3*G.tail i l s-3*G.tail i j false)
    (by decide) (G.x2 _ _ _ _ _) ?_ ?_ ?_
  · simpa [show (3:K)=0 by decide] using sub_ne_zero.mpr n
  · rw [G.read,G.read,e];ring
  · simpa [show (3:K)=0 by decide] using sub_eq_iff_eq_add'.mpr eq

theorem third3 (i j:K) :
    27≤power z (G.point i j false) (G.point i j true) 3 (G.slope i j):=by
  have n:=sub_ne_zero.mpr (G.apart i j).symm
  refine earns (h:=3)
    (Y:=G.tail i j true-G.tail i j false) (by decide) (G.x3 i j) ?_ ?_ ?_
  · simpa using n
  · rw [G.read,G.read];ring
  · simp [slope,div_mul_cancel₀ _ n]

theorem first4 (s:Bool) (n:k≠i) (e:G.e k l=G.e i j) (eq:G.f k l=G.f i j+r*(k-i)) :
    3≤power z (G.point i j false) (G.point k l s) 4 r:=by
  refine earns (h:=1)
    (Y:=((G.f k l).val:ℤ)-(G.f i j).val+3*G.tail k l s-3*G.tail i j false)
    (by decide) (G.x1 _ _ _ _ _ _) ?_ ?_ ?_
  · simpa [show (3:K)=0 by decide,show (9:K)=0 by decide] using sub_ne_zero.mpr n
  · rw [G.read,G.read,e];ring
  · simpa [show (3:K)=0 by decide,show (9:K)=0 by decide] using sub_eq_iff_eq_add'.mpr eq

theorem first_all (s:Bool) (n:k≠i) (e:G.e k l=G.e i j) :
    3≤allFour z (G.point i j false) (G.point k l s):=by
  refine earns_all (h:=1)
    (Y:=((G.f k l).val:ℤ)-(G.f i j).val+3*G.tail k l s-3*G.tail i j false)
    (by decide) (G.x1 _ _ _ _ _ _) ?_ ?_
  · simpa [show (3:K)=0 by decide,show (9:K)=0 by decide] using sub_ne_zero.mpr n
  · rw [G.read,G.read,e];ring

theorem second_all (s:Bool) (n:l≠j) (e:G.e i l=G.e i j) (f:G.f i l=G.f i j) :
    9≤allFour z (G.point i j false) (G.point i l s):=by
  refine earns_all (h:=2)
    (Y:=G.tail i l s-G.tail i j false) (by decide) (G.x2 _ _ _ _ _) ?_ ?_
  · simpa [show (3:K)=0 by decide] using sub_ne_zero.mpr n
  · rw [G.read,G.read,e,f];ring

theorem third4 (e:G.slope i j=0) :
    ∃r:K,27≤power z (G.point i j false) (G.point i j true) 4 r:=by
  have n:=sub_ne_zero.mpr (G.apart i j).symm
  have U:((G.tail i j true-G.tail i j false:ℤ):K)=0:=by
    simp only [slope,div_eq_zero_iff,n,or_false] at e
    simpa using e
  obtain ⟨c,hc⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp U
  refine unique_dir (h:=3) (Y:=c) (by decide) (G.x3 i j) ?_ ?_
  · simpa using n
  · rw [G.read,G.read];norm_num at hc ⊢;linear_combination 729*hc

#print axioms third4
end Group

end Torus.Pencil.Fuse
