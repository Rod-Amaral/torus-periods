import TorusFiveSquareBits
namespace Torus.Sixteen
open Finset

variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

theorem kill4 (h:Lead 4 w d) (k:Lead 8 z d) : 4*det w z=0:=by
  have E:=congrArg (fun y=>det y z) (parallel h k)
  change det (times 4 (w-times 2 z)) z=det 0 z at E
  simpa only [det_left,det_sub,det_self,mul_zero,sub_zero,
    show det 0 z=0 by simp [det]] using E

theorem kill2 (h:Lead 2 w d) (k:Lead 8 z d) : 2*det w z=0:=by
  rw [← det_left,h,show ink d=times 8 z from k.symm,det_left,det_self,mul_zero]

theorem cross28 (h:Lead 2 w e) (k:Lead 8 z d) (he:e≠0) (hd:d≠0) (ne:e≠d) :
    2*det w z=8:=by
  obtain ⟨u,rfl⟩:=half h.even.even
  rw [Lead,times_mul] at h
  change Lead 4 u e at h
  obtain ⟨v,rfl⟩:=half h.even
  rw [Lead,times_mul] at h
  rw [det_left,det_left,←mul_assoc,←mul_assoc]
  exact upper_bit h k he hd ne

theorem between (h:Lead 4 w d) (k:Lead 4 v d) (q:Lead 8 z d) :
    det w v=2*(det w z-det v z):=by
  have E:=vanish44 (parallel h q) (parallel k q)
  rw [det_sub,sub_det,sub_det,det_left,det_left,det_right,det_right,det_self,
    det_flip z v] at E
  linear_combination E

set_option synthInstance.maxSize 4096 in
theorem force (h:Lead 4 w d) (k:Lead 4 v d) (q:Lead 8 z d)
    (p:det w z≠0) (r:det w (v+z)≠0) (s:det v z≠0) (t:det v (z-w)≠0) :
    det w v=0:=by
  have A:det w (v+z)=det w v+det w z:=by simp [det];ring
  rw [A,between h k q] at r
  rw [sub_det,det_flip v w,between h k q] at t
  rw [between h k q]
  exact (by decide +kernel : ∀a b:H,4*a=0→4*b=0→a≠0→2*(a-b)+a≠0→
    b≠0→b- -(2*(a-b))≠0→2*(a-b)=0) _ _ (kill4 h q) (kill4 k q) p r s t

theorem force_twice (h:Lead 4 w d) (k:Lead 4 v d) (q:Lead 4 z d)
    (p:det w z=0) (r:det v z=0) : det w v=0:=by
  have E:=vanish44 (same h q) (same k q)
  rw [det_sub,sub_det,sub_det,det_flip z v,p,r,det_self] at E
  simpa using E

theorem impossible (h:Lead 4 x d) (k:Lead 4 y e) (hd:d≠0) (he:e≠0) (ne:d≠e)
    (a:det x (y-z)=0) (b:det y (z-x)=0) (c:det z (x-y)=0) : False:=by
  rw [sub_det] at a
  rw [sub_det,det_flip y x] at b
  rw [sub_det,det_flip z x,det_flip z y] at c
  have e : 2*det x y=0:=by linear_combination a + b - c
  rw [cross44 h k hd he ne] at e
  exact (by decide:(8:H)≠0) e

#print axioms force

end Torus.Sixteen
