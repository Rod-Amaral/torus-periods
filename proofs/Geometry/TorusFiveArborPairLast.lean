import TorusFiveArborPairClear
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

/-- Only one class may vary before digit a+d. There can be arbitrarily
many classes varying at digit a+d. -/
theorem oneEarlier (odd:2<p) (H:Feasible p (a+1) n z)
    (E:Almost p a (a+1) d z) (S:Short p a (d+1) z):Separated p a (a+1) z:=by
  intro x hx y hy xy
  have F:Fast p a (d+1) z x y:=S x hx y hy
  rcases E _ hx _ hy xy with K|K
  · obtain ⟨c,G,R⟩:=K.move odd H hx hy F
    exact ⟨c,G,.inl R⟩
  obtain ⟨c,G,R⟩:=K.move odd H hy hx F.symm
  exact ⟨c,G.symm,.inr R⟩

theorem lastPair_iff (odd:2<p):
    (∃z,Feasible p (a+1) (a+(d+1)+2) z ∧ Separated p a (a+1) z) ↔
      Block p a (a+(d+1)):=by
  constructor
  · rintro ⟨z,H,E⟩
    have Q:=E.bounded (k:=1) odd (by decide) H
    rw [onePrice odd,show a+(d+1)+2-(a+2)=d+1 by omega] at Q
    exact ⟨d,by omega,z,Q.project H (by omega),Q.short⟩
  intro U
  obtain ⟨z,H,E,S⟩:=(splitting (d:=d) (by decide:0<1) (by decide:1≤2)).mpr
    ⟨U,(onePrice odd).le⟩
  exact ⟨z,H,((Almost.weaken E).pairCut S).separated⟩

theorem nearPair_iff (odd:2<p):
    (∃z,Feasible p (a+1) (a+(d+1)+2) z ∧ Almost p a (a+1) d z ∧ Short p a (d+1) z) ↔
      Block p a (a+(d+1)):=by
  constructor
  · rintro ⟨z,H,E,S⟩
    exact (lastPair_iff odd).mp ⟨z,H,oneEarlier odd H E S⟩
  intro U
  obtain ⟨z,H,E,S⟩:=(splitting (d:=d) (by decide:0<1) (by decide:1≤2)).mpr
    ⟨U,(onePrice odd).le⟩
  have W:Deep p a (a+1) d z:=fun _ hx _ hy i I Q=>
    (pow_dvd_pow _ (by omega:i+d≤ i+(d+1))).trans (E _ hx _ hy i I Q)
  exact ⟨z,H,Almost.weaken W,S⟩

theorem cannotSeparate (odd:2<p) (ha:0<a) (hk:1<k)
    (H:Feasible p (a+k) n z) (tight:n≤2*(a+k)+1):¬Separated p a (a+k) z:=by
  intro E
  obtain ⟨D,_,_,W,V,S⟩:=E.rebuild odd ha (by omega:0<k) H
  exact noSeparation odd ha hk W tight V S

theorem cannotSeparateThree (ha:0<a) (hk:1<k) (big:6≤a+k)
    (H:Feasible 3 (a+k) n z) (tight:n≤2*(a+k)+2):¬Separated 3 a (a+k) z:=by
  intro E
  obtain ⟨D,_,_,W,V,S⟩:=E.rebuild (by decide) ha (by omega:0<k) H
  exact noTernarySeparation ha hk big W tight V S

#print axioms lastPair_iff
#print axioms nearPair_iff
#print axioms cannotSeparate
#print axioms cannotSeparateThree

end Divide

end Chain

end Torus
