import TorusFiveArborDivideBlock
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

open Orders
theorem lastShort (odd:2<p) (H:Feasible p (a+1) (a+D+2) z)
    (E:Deep p a (a+1) D z):Short p a D z:=by
  intro x hx y hy j J A Q
  have B:∃s:ZMod p,matchAt p D j s ((y:ℤ)-x) (z y-z x):=by
    by_cases C:(p:ℤ)^(j+D+1)∣z y-z x
    · exact ⟨0,by simpa [matchAt,Int.modEq_zero_iff_dvd,show j+1+D=j+D+1 by omega] using C⟩
    obtain ⟨s,_,K⟩:=slopeExists A (show Exact p (j+D) (z y-z x) from ⟨Q,C⟩)
    exact ⟨s,K⟩
  obtain ⟨s,K⟩:=B
  have Y:=hy.trans_le (Nat.pow_le_pow_right (prime p).pos (Nat.le_succ a))
  have L:wt a D s ((y:ℤ)-x) (z y-z x)≤exterior (a+1) D a s z x:=
    single_le_sum (f:=fun y:ℕ=>wt a D s ((y:ℤ)-x) (z y-z x))
      (fun _ _=>Nat.zero_le _) (mem_range.mpr Y)
  rw [wt_exact s D J A,ite_eq_left K,blocked odd H E hx s] at L
  exact (Nat.pow_pos (prime p).pos).not_ge L

theorem reverse (odd:2<p) (H:Feasible p (a+1) (a+D+2) z)
    (C:DecidedBy p (a+1) a (a+D) z):
    Feasible p a (a+D) z ∧ Short p a D z:=by
  have E:=lastDeep C
  have S:=lastShort odd H E
  exact ⟨project H (by omega) E S,S⟩

theorem last_iff (odd:2<p):
    (∃z,Feasible p (a+1) (a+(d+1)+2) z ∧ DecidedBy p (a+1) a (a+(d+1)) z) ↔
      Block p a (a+(d+1)):=by
  constructor
  · rintro ⟨z,H,C⟩
    exact ⟨d,by omega,z,reverse odd H C⟩
  intro Q
  obtain ⟨z,H,E,_⟩:=(splitting (d:=d) (by decide:0<1) (by decide:1≤2)).mpr
    ⟨Q,(onePrice odd).le⟩
  exact ⟨z,H,fun x hx y hy C=>E _ hx _ hy a le_rfl C⟩

theorem repeat_iff (odd:2<p):
    (∃z,Feasible p (a+1) (a+d+1+2) z ∧ DecidedBy p (a+1) a (a+d+1) z) ↔
      ∃z,Feasible p a (a+d+1) z ∧ ∃s:ZMod p,∀x<p^a,load a d s z x=0:=by
  rw [←block_iff,add_assoc a d 1]
  exact last_iff odd

#print axioms reverse
#print axioms last_iff
#print axioms repeat_iff

end Divide

end Chain

end Torus
