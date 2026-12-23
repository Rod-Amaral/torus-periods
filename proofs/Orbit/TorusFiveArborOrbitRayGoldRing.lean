import TorusFiveArborOrbitRayGold
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

structure A where
  r:ℤ
  s:ℤ
deriving DecidableEq

instance : Add A:=⟨fun x y=>⟨x.r+y.r,x.s+y.s⟩⟩
instance : Neg A:=⟨fun x=>⟨-x.r,-x.s⟩⟩
instance : Sub A:=⟨fun x y=>x + -y⟩
instance : Mul A:=⟨fun x y=>⟨x.r*y.r+x.s*y.s,x.r*y.s+x.s*y.r+x.s*y.s⟩⟩

def A.atRoot (w:F) (x:A):F:=x.r+x.s*w

variable {w:ZMod q}

theorem plus (w:F) (x y:A):(x+y).atRoot w=x.atRoot w+y.atRoot w:=by
  change A.atRoot w ⟨x.r+y.r,x.s+y.s⟩=_
  unfold A.atRoot
  push_cast
  ring

theorem minus (w:F) (x y:A):(x-y).atRoot w=x.atRoot w-y.atRoot w:=by
  change A.atRoot w ⟨x.r+ -y.r,x.s+ -y.s⟩=_
  unfold A.atRoot
  push_cast
  ring

theorem neg (w:F) (x:A):(-x).atRoot w= -x.atRoot w:=by
  change A.atRoot w ⟨-x.r,-x.s⟩=_
  unfold A.atRoot
  push_cast
  ring

theorem times (W:w^2=w+1) (x y:A):(x*y).atRoot w=x.atRoot w*y.atRoot w:=by
  change A.atRoot w ⟨x.r*y.r+x.s*y.s,x.r*y.s+x.s*y.r+x.s*y.s⟩=_
  unfold A.atRoot
  push_cast
  linear_combination -(x.s:F)*y.s*W

structure Q where
  a:A
  x:A
  y:A
  z:A
deriving DecidableEq

def Q.times (g h:Q):Q:=
  ⟨g.a*h.a-g.x*h.x-g.y*h.y-g.z*h.z,
    g.a*h.x+g.x*h.a+g.y*h.z-g.z*h.y,
    g.a*h.y+g.y*h.a+g.z*h.x-g.x*h.z,
    g.a*h.z+g.z*h.a+g.x*h.y-g.y*h.x⟩

def Q.scale (u:A) (g:Q):Q:=⟨u*g.a,u*g.x,u*g.y,u*g.z⟩
def Q.norm (g:Q):A:=g.a*g.a+g.x*g.x+g.y*g.y+g.z*g.z
def Q.det (u v w:Q):A:=
  u.x*(v.y*w.z-v.z*w.y)+u.y*(v.z*w.x-v.x*w.z)+u.z*(v.x*w.y-v.y*w.x)

end Torus.Duplex.Gold
