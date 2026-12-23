import TorusFiveArborOrbitRayWeighPick
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]

variable {g h:Pick t q}


theorem covered (I:i=k ∨ i=l) (J:j=k ∨ j=l) {m:Fin t} (M:m=k ∨ m=l)
    (H:i≠j ∧ i≠m ∧ j≠m):False:=by
  rcases I with rfl|rfl <;> rcases J with rfl|rfl <;> rcases M with rfl|rfl <;> tauto

def pick (g:Pick t q) (w:Ix q 1):Ix q t:=(g w.2.1 w.2.2,w.2)

omit [Fact q.Prime] in
theorem pick_injective (g:Pick t q):Function.Injective (pick g):=by
  intro u v e
  exact Prod.ext (Subsingleton.elim _ _) (Prod.mk.inj e).2

def Track.view (A:Track F P i j g c):Board q a (b+1) 1 where
  h:=fun w=>F.h (pick g w)
  ok:=by
    intro m n r mn mr nr U V
    have H:=F.ok (pick g m) (pick g n) (pick g r) ((pick_injective g).ne mn)
      ((pick_injective g).ne mr) ((pick_injective g).ne nr) U V
    exact (covered (A.row _ _) (A.row _ _) (A.row _ _) H).elim

omit [Fact q.Prime] in
theorem Track.copy (A:Track F P i j g c) (x y:ZMod 2) (u v:ZMod q):
    F.E (g x u,x,u)=F.E (g y v,y,v):=
  near (A.rooted _ _ x) (A.rooted _ _ y) ((A.matchAt _ _).trans (A.matchAt _ _).symm)

theorem Track.fixed (A:Track F P i j g c) (x:ZMod 2):A.view.Solid (0,x):=
  fun u=>A.copy x x u 0

def range (F:Board q a (b+1) t) (g:Pick t q) (x:ZMod 2):=
  univ.image (fun u=>F.S (g x u,x,u))

theorem Track.price (A:Track F P i j g c) (big:17≤q) (xy:x≠y):
    (range F g x).card=q:=
  Palette.all_values (P:=(0,x)) (Q:=(0,y)) big xy (A.fixed x) (A.fixed y) (A.copy x y 0 0)

end
end Torus.Duplex.Ridge.Weighted
