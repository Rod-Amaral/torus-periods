import TorusFiveArborLevelTrace
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

def Orderly (p M N :ℕ) [Fact p.Prime] (Z:ℕ→ℤ):Prop:=
  ∀ ⦃a n:ℕ⦄ ⦃z:ℕ→ℤ⦄, Below p M N Z (a+2) n z → ¬Quiet p (a+2) z →
    ¬Active (root p z) → ∀i:ZMod p,¬Quiet p (a+1) (child z i)

def Occurs (p M N:ℕ) [Fact p.Prime] (Z:ℕ→ℤ) (A h d:ℕ) (s:ZMod p):Prop:=
  ∃z,Below p M N Z (A+d+1) (h+2*d) z ∧ Thin p (A+d) d s z

structure Stage (p M N:ℕ) [Fact p.Prime] (Z:ℕ→ℤ) (A h D:ℕ) (s:ZMod p)
    (b a n:ℕ) (z:ℕ→ℤ):Prop where
  top:Feasible p M N Z
  node:Below p M N Z (a+1) n z
  low:Thin p a D s z
  dims:a+b=A+D
  high:n+b=h+2*D
  past:∀d<D,¬Occurs p M N Z A h d s

theorem Stage.good (E:Stage p M₀ N₀ Z₀ A h D s b a n z):Feasible p (a+1) n z:=
  E.node.valid E.top

theorem Stage.down (E:Stage p M₀ N₀ Z₀ A h D s b (a+1) (n+1) z) (i:F):
    Stage p M₀ N₀ Z₀ A h D s (b+1) a n (child z i):=
  ⟨E.top,E.node.branch i,E.low.branch E.good.lip i,by have:=E.dims;omega,
    by have:=E.high;omega,E.past⟩

theorem Stage.reject (E:Stage p M₀ N₀ Z₀ A h D s b a n z) (enough:b≤t+1+k) (small:t+1+k≤D)
    (P:Prefix p (a+1) t z) (N:r≠0) (zero:∀x<p^(a+1),load (a+1) t r z x=0)
    (chain:∀j<k,Room p a (t+1+j) z):False:=by
  have B:=E.dims
  have V:=E.high
  let d:=D-(t+1+k)
  let u:=t+1+k-b
  let h₀:=h+2*d
  have L:d<D:=by unfold d;omega
  have T:n=h₀+u+(k+1)+t:=by unfold h₀ u d;omega
  have R:D=d+(k+1)+t:=by unfold d;omega
  have X:a=A+d+u:=by unfold d u;omega
  have G:=E.node
  have Z:=E.low
  rw [T] at G
  rw [R] at Z
  obtain ⟨w,W,Y⟩:=Trace.both E.top G Z P N zero chain
  rw [X] at W Y
  exact E.past d L (Trace.prune (n:=h₀) (k:=u) E.top W Y)

#print axioms Stage.reject

end Depth

end Torus.Pencil.Arbor
