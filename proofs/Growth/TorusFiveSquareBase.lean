import TorusFiveBinaryRemaining
namespace Torus.Sixteen
open Finset
open scoped Classical

abbrev F:=ZMod 2
abbrev H:=ZMod 16
abbrev U:=F × F
abbrev V:=H × H
abbrev I:=Fin 15

def times (a:H) (x:V) : V := (a*x.1,a*x.2)
def det (x y:V) : H := x.1*y.2-x.2*y.1
def ink (d:U) : V := (8*d.1.val,8*d.2.val)
def Lead (a:H) (x:V) (d:U) := times a x=ink d
def digit (k:ℕ) (x:V) : U := (↑(x.1.val/k),↑(x.2.val/k))

variable {a b:H} {x y z:V} {d e:U}

theorem plus (d:U) : d+d=0:=(by decide +kernel:∀d:U,d+d=0) _
theorem minus (d:U) : -d=d:=(by decide +kernel:∀d:U,-d=d) _
theorem diff (d e:U) : d-e=d+e:=by rw [sub_eq_add_neg,minus]
theorem ink_add (d e:U) : ink (d+e)=ink d+ink e:=(by decide +kernel:
  ∀d e:U, ink (d+e)=ink d+ink e) _ _
theorem ink_sub (d e:U) : ink (d-e)=ink d-ink e:=(by decide +kernel:
  ∀d e:U, ink (d-e)=ink d-ink e) _ _
theorem ink_eq (d e:U) : ink d=ink e ↔ d=e:=(by decide +kernel:
  ∀d e:U, ink d=ink e ↔ d=e) _ _

theorem times_sub (a:H) (x y:V) : times a (x-y)=times a x-times a y:=by
  ext <;> simp [times,mul_sub]

theorem times_mul (a b:H) (x:V) : times a (times b x)=times (a*b) x:=by
  ext <;> simp [times,mul_assoc]

theorem Lead.sub (h:Lead a x d) (k:Lead a y e) : Lead a (x-y) (d-e):=by
  rw [Lead,times_sub,ink_sub,h,k]

theorem Lead.even (h:Lead a x d) : Lead (2*a) x 0:=by
  rw [Lead,←times_mul,h]
  exact (by decide +kernel:∀t:U, times 2 (ink t)=ink 0) d

theorem Lead.unique (h:Lead a x d) (g:Lead a x e) : d=e:=
  (ink_eq _ _).mp (h.symm.trans g)

theorem det_flip (x y:V) : det x y = -det y x:=by unfold det;ring
theorem det_sub (x y z:V) : det (x-y) z=det x z-det y z:=by simp [det];ring
theorem sub_det (x y z:V) : det x (y-z)=det x y-det x z:=by simp [det];ring
theorem det_left (a:H) (x y:V) : det (times a x) y = a*det x y:=by simp [det,times];ring
theorem det_right (a:H) (x y:V) : det x (times a y) = a*det x y:=by simp [det,times];ring
theorem det_self (x:V) : det x x=0:=by simp [det,mul_comm]

theorem cancel (h:Lead a x 0) (g:Lead b y 0)
    (id:∀u v:H,a*u=0→b*v=0→u*v=0) : det x y=0:=by
  obtain ⟨l,r⟩:=Prod.mk.inj h
  obtain ⟨p,q⟩:=Prod.mk.inj g
  exact sub_eq_zero.mpr ((id _ _ l q).trans (id _ _ r p).symm)

theorem vanish44 (h:Lead 4 x 0) (g:Lead 4 y 0) : det x y=0:=
  cancel h g (by decide +kernel)
theorem vanish28 (h:Lead 2 x 0) (g:Lead 8 y 0) : det x y=0:=
  cancel h g (by decide +kernel)

#print axioms vanish44

end Torus.Sixteen
