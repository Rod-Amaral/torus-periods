import TorusFiveSquareForce
namespace Torus.Sixteen
open Finset

variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

set_option synthInstance.maxSize 4096

theorem eight (h:Lead 2 w d) (k:Lead 8 z d) (nz:det w z≠0) : det w z=8:=
  (by decide +kernel:∀a:H,2*a=0→a≠0→a=8) _ (kill2 h k) nz

theorem coax (h:Lead 4 w d) (k:Lead 4 v d) (q:Lead 8 z d)
    (p:2*det w z=8) (r:2*det v z=8) : det w v=0:=by
  rw [between h k q,mul_sub,p,r,sub_self]

theorem twisted (h:Lead 4 w d) (k:Lead 2 x e) (l:Lead 2 y f) (q:Lead 8 z d)
    (hd:d≠0) (he:e≠0) (hf:f≠0) (ne:e≠d) (nf:f≠d)
    (p:det w z≠0) (r:det w (y+z)≠0) (s:det (w-x) (z-x)≠0)
    (t:det (w-x) (y+z-x)≠0) : False:=by
  have E:det w (y+z)=det w y+det w z:=by simp [det];ring
  have F:det x (y+z)=det x y+det x z:=by simp [det];ring
  have X:=cross42 h k hd he ne.symm
  have Y:=cross42 h l hd hf nf.symm
  rw [E,Y] at r
  rw [det_sub,sub_det,sub_det,X,det_self] at s
  rw [det_sub,sub_det,sub_det,E,F,X,Y,det_self,vanish44 k.even l.even] at t
  exact (by decide +kernel:∀a b:H,4*a=0→2*b=8→a≠0→8+a≠0→
    a-8-(b-0)≠0→8+a-8-(0+b-0)≠0→False) _ _ (kill4 h q) (cross28 k q he hd ne) p r s t

theorem lace (h:Lead 4 w d) (k:Lead 2 x e) (l:Lead 2 y e) (q:Lead 8 z d)
    (hd:d≠0) (he:e≠0) (ne:e≠d)
    (p:det w z≠0) (r:det (y+w) z≠0) (s:det (w-x) (z-x)≠0)
    (t:det (y+w-x) (z-x)≠0) : 2*det w z=det x z+det y z:=by
  have E:det (y+w) z=det y z+det w z:=by simp [det];ring
  have F:det (y+w) x=det y x+det w x:=by simp [det];ring
  have X:=cross42 h k hd he ne.symm
  rw [E] at r
  rw [det_sub,sub_det,sub_det,X,det_self] at s
  rw [det_sub,sub_det,sub_det,E,F,X,det_self,vanish44 l.even k.even] at t
  exact (by decide +kernel:∀a b c:H,4*a=0→2*b=8→2*c=8→a≠0→c+a≠0→
    a-8-(b-0)≠0→c+a-(0+8)-(b-0)≠0→2*a=b+c) _ _ _ (kill4 h q)
      (cross28 k q he hd ne) (cross28 l q he hd ne) p r s t

theorem fold (k:Lead 2 x e) (l:Lead 2 y e) (q:Lead 8 z d) (m:Lead 8 v d)
    (a:2*det w z=det x z+det y z) (b:2*det w v=det x v+det y v) :
    2*det w (z-v)=0:=by
  have S:=vanish28 (same k l) (same q m)
  have K:Lead 2 (times 2 y) 0:=by rw [Lead,times_mul];exact l.even
  have T:=vanish28 K (same q m)
  rw [det_sub,sub_det,sub_det] at S
  rw [det_left,sub_det] at T
  rw [sub_det,mul_sub,a,b]
  linear_combination S + T

#print axioms lace

end Torus.Sixteen
