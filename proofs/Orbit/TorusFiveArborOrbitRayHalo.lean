import TorusFiveArborOrbitRayRailOne
namespace Torus.Duplex.Ridge.Halo
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


def Incidence (q h n:ℕ) [Fact q.Prime]:Prop:=
  ∀X Y:ZMod q→ZMod q,∀U V:Finset (ZMod q),
    h≤U.card → Unbent X U → Arc (Parabola.graph Y) →
    (∀u∈U,X u≠Y u) →
    (∀u∈U,∀v∈V,∀w∈V,v≠w → det (v,Y v) (w,Y w) (u,X u)≠0) →
    V.card≤n

structure Gains (q R h n s:ℕ) [Fact q.Prime]:Prop where
  big:17≤q
  basic:2≤h
  count:6*h*R≤q
  space:0<R
  bits:1≤s
  room:q≤2^s
  rare:3*(s+1)*n<q
  thin:Incidence q h n

theorem Gains.lt (G:Gains q R h n s):R<q:=by
  have H:=Nat.mul_le_mul_right R G.basic
  have :=G.count
  have :=G.space
  nlinarith

end
end Torus.Duplex.Ridge.Halo
