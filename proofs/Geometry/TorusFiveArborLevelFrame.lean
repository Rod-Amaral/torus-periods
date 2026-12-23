import TorusFiveArborLevelThin
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

def Possible (p a d:ℕ) [Fact p.Prime] (s:ZMod p):Prop:=
  ∃z,Feasible p (a+d+1) (heightIndex p (a+1)+2*d) z ∧ Thin p (a+d) d s z

structure Frame (p A D:ℕ) [Fact p.Prime] (s:ZMod p) (b a n:ℕ) (z:ℕ→ℤ):Prop where
  good:Feasible p (a+1) n z
  low:Thin p a D s z
  dims:a+b=A+D
  high:n+b=heightIndex p (A+1)+2*D
  past:∀d<D,¬Possible p A d s

theorem Frame.down (E:Frame p A D s b (a+1) (n+1) z) (i:F):
    Frame p A D s (b+1) a n (child z i):=
  ⟨E.good.restrict i,E.low.branch E.good.lip i,by have:=E.dims;omega,
    by have:=E.high;omega,E.past⟩

theorem prune (H:Feasible p (a+k+1) (n+k) z) (L:Thin p (a+k) d s z):
    ∃w,Feasible p (a+1) n w ∧ Thin p a d s w:=by
  induction k generalizing z with
  | zero=>exact ⟨z,H,L⟩
  | succ k ih=>exact ih (H.restrict 0) (L.branch H.lip 0)

theorem Frame.reject (E:Frame p A D s b a n z) (enough:b≤t+1+k) (small:t+1+k≤D)
    (P:Prefix p (a+1) t z) (N:r≠0) (zero:∀x<p^(a+1),load (a+1) t r z x=0)
    (chain:∀j<k,Room p a (t+1+j) z):False:=by
  have B:=E.dims
  have V:=E.high
  let d:=D-(t+1+k)
  let u:=t+1+k-b
  let h:=heightIndex p (A+1)+2*d
  have L:d<D:=by unfold d;omega
  have T:n=h+u+(k+1)+t:=by unfold h u d;omega
  have R:D=d+(k+1)+t:=by unfold d;omega
  have X:a=A+d+u:=by unfold d u;omega
  have G:=E.good
  have Z:=E.low
  rw [T] at G
  rw [R] at Z
  obtain ⟨w,W,Y⟩:=removeBoth G Z P N zero chain
  rw [X] at W Y
  exact E.past d L (prune (n:=h) (k:=u) W Y)

#print axioms Frame.reject

end Depth

end Torus.Pencil.Arbor
