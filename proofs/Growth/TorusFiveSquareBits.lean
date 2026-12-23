import TorusFiveSquareBase
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

theorem first (x y:V) : Lead 8 (x-y) (digit 1 x-digit 1 y):=by
  have v:∀z:V, Lead 8 z (digit 1 z):=by unfold Lead;decide +kernel
  exact (v x).sub (v y)

theorem later {n:ℕ} (h:Lead (2*a) (x-y) 0)
    (id:∀ u v:H,(2*a)*(u-v)=0 → a*(u-v)=
     8*((((↑(u.val/n):F)-(↑(v.val/n):F)).val):H)) :
    Lead a (x-y) (digit n x-digit n y):=by
  obtain ⟨l,r⟩:=Prod.mk.inj h
  exact Prod.ext (id _ _ l) (id _ _ r)

theorem second (h:Lead 8 (x-y) 0) : Lead 4 (x-y) (digit 2 x-digit 2 y):=
  later h (by decide +kernel)
theorem third (h:Lead 4 (x-y) 0) : Lead 2 (x-y) (digit 4 x-digit 4 y):=
  later h (by decide +kernel)
theorem fourth (h:Lead 2 (x-y) 0) : Lead 1 (x-y) (digit 8 x-digit 8 y):=
  later h (by decide +kernel)

theorem half (h:Lead 8 x 0) : ∃u:V,x=times 2 u:=by
  have g : ∀a:H,8*a=0→∃v:H,a=2*v:=by decide +kernel
  obtain ⟨l,r⟩:=Prod.mk.inj h
  obtain ⟨p,hp⟩:=g x.1 l
  obtain ⟨q,hq⟩:=g x.2 r
  exact ⟨(p,q),Prod.ext hp hq⟩

theorem upper_bit (h:Lead 8 x d) (k:Lead 8 y e) (l:d≠0) (r:e≠0) (ne:d≠e) :
    8*det x y=8:=by
  rw [←det_left,h]
  have z:Lead 8 y (digit 1 y):=(show ∀v:V,Lead 8 v (digit 1 v) by unfold Lead;decide +kernel) y
  have eq:=k.unique z
  subst e
  exact (by decide +kernel:∀d:U,∀y:V,d≠0→digit 1 y≠0→d≠digit 1 y→det (ink d) y=8) d y l r ne

theorem cross44 (h:Lead 4 x d) (k:Lead 4 y e) (l:d≠0) (r:e≠0) (ne:d≠e) :
    2*det x y=8:=by
  obtain ⟨u,rfl⟩:=half h.even
  obtain ⟨v,rfl⟩:=half k.even
  rw [Lead,times_mul] at h k
  rw [det_left,det_right,←mul_assoc,←mul_assoc]
  exact upper_bit h k l r ne

theorem cross42 (h:Lead 4 x d) (k:Lead 2 y e) (l:d≠0) (r:e≠0) (ne:d≠e) :
    det x y=8:=by
  obtain ⟨v,rfl⟩:=half k.even.even
  rw [Lead,times_mul] at k
  rw [det_right]
  exact cross44 h k l r ne

theorem parallel (h:Lead 4 w d) (k:Lead 8 z d) : Lead 4 (w-times 2 z) 0:=by
  rw [Lead,times_sub,times_mul,h,show (4:H)*2=8 by decide,k,sub_self];rfl

theorem same (h:Lead a x d) (k:Lead a y d) : Lead a (x-y) 0:=by
  rw [Lead,times_sub,h,k,sub_self];rfl

#print axioms cross42

end Torus.Sixteen
