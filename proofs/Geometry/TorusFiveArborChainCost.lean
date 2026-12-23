import TorusFiveArborChainShear
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

theorem price (H:Feasible p a (a+d+1) z) (hk:0<k)
    (expensive:n*(a+d+1)+heightIndex p k<heightIndex p (n*a+k)) (s:ZMod p):
    ∃x<p^a,0<load a d s z x:=by
  by_contra! L
  exact expensive.not_ge (from_missing H (s:=s)
    (fun x hx=>Nat.eq_zero_of_le_zero (L x hx)) hk n)

theorem onePrice (odd:2<p):heightIndex p 1=2:=by
  rw [heightIndex,pow_one,formula_odd_prime p (prime p) odd,Nat.factorization_pow_self (prime p)]

theorem width27_top (H:Feasible 3 3 7 z) (r:ZMod 3):∃x<27,0<load 3 3 r z x:=by
  have B:1*(3+3+1)+heightIndex 3 1<heightIndex 3 (1*3+1):=by
    rw [onePrice (by decide:2<3)]
    have K:=Torus.Pencil.Fuse.Arbor.ternaryLower (A:=1*3+1) (by decide)
    omega
  exact price (a:=3) (d:=3) H (by decide:0<1) B r

theorem cubeRepeat (odd:2<p) (H:Feasible p 3 7 z)
    (empty:∀x<p^3,load 3 3 s z x=0):
    heightIndex p 4=9 ∧ ∀n,∀k,0<k → heightIndex p (n*3+k)≤n*7+heightIndex p k:=by
  have K:=fun n k h=>from_missing (a:=3) (d:=3) H empty (k:=k) h n
  refine ⟨le_antisymm ?_ (odd_index (by decide:1<4) odd),K⟩
  have E:=K 1 1 (by decide)
  rw [onePrice odd] at E
  exact E

theorem shorter729 {r:ZMod 3} (H:Feasible 3 5 12 z)
    (empty:∀x<243,load 5 6 r z x=0):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  have K:=fun n k h=>from_missing (a:=5) (d:=6) H empty (k:=k) h n
  refine ⟨?_,K⟩
  have E:=K 1 1 (by decide)
  rw [onePrice (by decide:2<3)] at E
  have A:heightIndex 3 6=14:=le_antisymm E
    (Torus.Pencil.Fuse.Arbor.ternaryLower (by decide:4≤6))
  rw [show 729=(3:ℕ)^6 by decide,power_index (prime 3) (by decide:0<6),A]
  decide

#print axioms width27_top
#print axioms cubeRepeat
#print axioms shorter729

end Chain

end Torus
