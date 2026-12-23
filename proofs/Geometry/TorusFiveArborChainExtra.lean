import TorusFiveArborChainLoad
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

open Torus.Pencil.Arbor.Depth
variable {D:ℕ}

/-- At the first odd-prime lower bound, a repeatable block has the peak
    guarantee even when only one digit remains beyond the direction. -/
theorem oneLeft (odd:2<p) (H:Feasible p (a+1) (2*(a+1)+1) z)
    (S:Short p (a+1) (a+1+1) z) (N:s≠0) (low:D≤a):
    ∃x<p^(a+1),p^a+p^(a-D)≤2*load (a+1) D s z x:=by
  rw [two_mul] at H
  apply guaranteed odd low H S N (by omega) (by decide:0<1) (by omega)
  rw [onePrice odd]
  have:=odd_index (p:=p) (by omega:1<a+1+1-D) odd
  omega

theorem at243 (H:Feasible 3 5 12 z) (S:Short 3 5 7 z)
    {r:ZMod 3} (N:r≠0) (low:D≤2):
    ∃x<243,81+3^(4-D)≤2*load 5 D r z x:=by
  have E:4+1+6+1+heightIndex 3 1≤heightIndex 3 (4+1+1-D)+2*D:=by
    rw [onePrice (by decide:2<3)]
    have:=Torus.Pencil.Fuse.Arbor.ternaryLower (by omega:4≤4+1+1-D)
    omega
  exact guaranteed (a:=4) (d:=6) (by decide) (by omega) H S N (by omega) (by decide:0<1) (by omega) E

theorem noEarly243 (H:Feasible 3 5 12 z) (S:Short 3 5 7 z)
    (P:Prefix 3 5 2 z) (v:¬Prefix 3 5 3 z):¬DecidedBy 3 5 2 3 z:=by
  intro det
  have B:Block 3 3 7:=smaller (a:=2) (k:=1) (t:=2) (d:=3) (by decide) H S P v (by decide) det
  obtain ⟨w,W,r,R⟩:=(block_iff (a:=3) (d:=3)).mp B
  obtain ⟨x,hx,L⟩:=width27_top W r
  exact L.ne' (R x hx)

#print axioms oneLeft
#print axioms at243
#print axioms noEarly243

end Chain

end Torus
