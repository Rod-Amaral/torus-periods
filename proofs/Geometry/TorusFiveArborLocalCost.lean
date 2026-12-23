import TorusFiveArborLocalRepeat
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

theorem cannotAlmost (odd:2<p) (ha:0<a) (hk:1<k)
    (H:Feasible p (a+k) n z) (tight:n≤2*(a+k)+1)
    (E:Almost p a (a+k) D z):¬Short p a D z:=by
  intro S
  have:=prefixCost odd ha (projectAlmost H (by omega) E S) S
  have:=E.toll odd ha (by omega:0<k) H
  have:=odd_index hk odd
  omega

theorem cannotAlmostThree (ha:0<a) (hk:1<k) (big:6≤a+k)
    (H:Feasible 3 (a+k) n z) (tight:n≤2*(a+k)+2)
    (E:Almost 3 a (a+k) D z):¬Short 3 a D z:=by
  intro S
  have P:=projectAlmost H (by omega) E S
  have:=prefixCost (by decide) ha P S
  have:=E.toll (by decide) ha (by omega:0<k) H
  have:=odd_index hk (by decide:2<3)
  by_cases J:3≤a
  · have:=ternaryPrefix J P S
    omega
  have:=Torus.Pencil.Fuse.Arbor.ternaryLower (by omega:4≤k)
  omega

omit [Fact p.Prime] in
theorem Almost.weaken (H:Deep p a m D z):Almost p a m D z:=
  fun _ _ _ _ _=>.inl (fun _ hx _=>H _ hx)

theorem oneException_iff (odd:2<p) (ha:0<a) (hk:0<k) (kh:k≤h):
    (∃z,Feasible p (a+k) (a+(d+1)+h) z ∧ Almost p a (a+k) (d+1) z ∧ Short p a (d+1) z) ↔
      Splits p a k (d+1) (a+(d+1)+h):=by
  constructor
  · rintro ⟨z,H,E,S⟩
    have B:=E.toll odd ha hk H
    exact (splitting hk kh).mpr ⟨⟨d,by omega,z,projectAlmost H (by omega) E S,S⟩,by omega⟩
  rintro ⟨z,H,E,S⟩
  exact ⟨z,H,Almost.weaken E,S⟩

#print axioms cannotAlmost
#print axioms cannotAlmostThree
#print axioms oneException_iff

end Divide

end Chain

end Torus
