import TorusFiveArborOrbitRayGladeClear
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)} {u v w:Word h}

variable [CommMonoid β]

structure Lift (G:Route α h) (β:Type) [CommMonoid β] where
  scale:Fin h → α → β
  undo:∀i x,scale i (G.go i x)*scale i x=1

def Lift.top (L:Lift G β):Route (α×β) h where
  go i p:=(G.go i p.1,L.scale i p.1*p.2)
  back:=by
    intro i p
    simp [G.back,←mul_assoc,L.undo]

def Lift.total (L:Lift G β):Word h → α → β
 | [],_=>1
 | i::w,x=>L.scale i (path G w x)*L.total w x

theorem Lift.action (L:Lift G β) (w:Word h) (x:α) (c:β):
    path L.top w (x,c)=(path G w x,L.total w x*c):=by
  induction w with
  | nil=>simp [path,total]
  | cons i w ih=>rw [path,path,ih,total,mul_assoc];rfl

theorem Lift.commute (L:Lift G β) (U:path G u x=x) (V:path G v x=x):
    path L.top (u++v) (x,1)=path L.top (v++u) (x,1):=by
  rw [path_mul,path_mul]
  simp only [L.action,U,V,mul_one]
  rw [mul_comm]

theorem Lift.abelian (L:Lift G β) (H:∀x w,¬loop L.top ((m+m)+(m+m)) (x,1) w):Abelian G m:=by
  intro x u v U V A
  have P:(u++v).length≤m+m:=by
    rw [List.length_append]
    exact Nat.add_le_add U.2.2.1 V.2.2.1
  have E:(v++u).length=(u++v).length:=by simp [add_comm]
  obtain ⟨w,W,B,Q,K⟩:=shorten L.top (v++u) (x,1)
  have D:Unique L.top (m+m) (x,1) univ:=
    Unique.of_no_loop (fun w V=>False.elim (H x w V))
  have J:u++v=w:=D _ _ ⟨A,fun _ _=>mem_univ _⟩ ⟨W,fun _ _=>mem_univ _⟩ P (B.trans (E.le.trans P))
    ((L.commute U.2.2.2 V.2.2.2).trans K.symm)
  exact J.trans (Q (by rw [←J,E]))

end
end Torus.Duplex.Forest
