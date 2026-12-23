import TorusFiveArborDivideCriterion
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
theorem lower (odd:2<p) (hk:0<k) (H:Feasible p k h z):heightIndex p k≤h:=by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact (feasible_iff (by omega:0<b+1) (H.high_odd odd).le).mp ⟨z,H⟩

theorem toll (odd:2<p) (hk:0<k) (H:Feasible p (a+k) n z)
    (E:Deep p a (a+k) D z):a+D+heightIndex p k≤n:=by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  have A:=H.raise_height (show n≤a+D+(n-(a+D)) by omega)
  obtain ⟨w,W,_⟩:=tail A E (x:=0) (Nat.pow_pos (prime p).pos)
  have:=lower odd hk W
  have:=W.high_odd odd
  omega

theorem prefixCost (odd:2<p) (ha:0<a) (H:Feasible p a (a+D) z)
    (S:Short p a D z):2*a+1≤a+D:=by
  have A:=lower odd ha H
  by_cases U:1<a
  · exact (odd_index U odd).trans A
  have E:a=1:=by omega
  subst a
  rw [onePrice odd] at A
  by_contra! L
  have R:D=1:=by omega
  subst D
  obtain ⟨x,hx,V⟩:=single odd H (0:ZMod p)
  have B:=((short_iff z).mp S x hx)
  have:=V.trans (slice_le (x:=x) (z:=z))
  omega

theorem noSeparation (odd:2<p) (ha:0<a) (hk:1<k)
    (H:Feasible p (a+k) n z) (tight:n≤2*(a+k)+1)
    (E:Deep p a (a+k) D z):¬Short p a D z:=by
  intro S
  have:=prefixCost odd ha (project H (by omega) E S) S
  have:=toll odd (by omega:0<k) H E
  have:=odd_index hk odd
  omega

theorem ternaryPrefix (ha:3≤a) (H:Feasible 3 a (a+D) z)
    (S:Short 3 a D z):2*a+2≤a+D:=by
  have A:=lower (by decide:2<3) (by omega) H
  by_cases K:4≤a
  · exact (Torus.Pencil.Fuse.Arbor.ternaryLower K).trans A
  have:=odd_index (by omega:1<a) (by decide:2<3)
  by_contra! L
  have a3:a=3:=by omega
  have D4:D=4:=by omega
  subst a D
  obtain ⟨x,hx,V⟩:=width27_top H 0
  exact V.ne' ((short_iff (d:=3) z).mp S x hx)

theorem noTernarySeparation (ha:0<a) (hk:1<k) (big:6≤a+k)
    (H:Feasible 3 (a+k) n z) (tight:n≤2*(a+k)+2)
    (E:Deep 3 a (a+k) D z):¬Short 3 a D z:=by
  intro S
  have P:=project H (by omega) E S
  have:=prefixCost (by decide) ha P S
  have:=toll (by decide) (by omega:0<k) H E
  have:=odd_index hk (by decide:2<3)
  by_cases J:3≤a
  · have:=ternaryPrefix J P S
    omega
  have:=Torus.Pencil.Fuse.Arbor.ternaryLower (by omega:4≤k)
  omega

#print axioms noSeparation
#print axioms noTernarySeparation

end Divide

end Chain

end Torus
