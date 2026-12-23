import TorusFiveArborPairPrice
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

/-- The gap between two representatives can be compared to either of
their own internal minima. There is no common bound in this definition. -/
def Separated (p a m:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<p^a,∀y<p^a,x≠y → ∃d,Fast p a d z x y ∧
    (DeepAt p a m d z x ∨ DeepAt p a m d z y)

omit [Fact p.Prime] in
theorem PairCut.separated (E:PairCut p a m D z):Separated p a m z:=by
  intro x hx y hy xy
  obtain ⟨d,_,F,K⟩:=E _ hx _ hy xy
  exact ⟨d,F,K⟩

theorem Separated.bounded (odd:2<p) (hk:0<k)
    (H:Feasible p (a+k) n z) (E:Separated p a (a+k) z):
    PairCut p a (a+k) (n-(a+heightIndex p k)) z:=by
  intro x hx y hy xy
  obtain ⟨d,S,T⟩:=E _ hx _ hy xy
  refine ⟨d,?_,S,T⟩
  rcases T with V|V
  · have:=V.toll odd hk H hx
    omega
  have:=V.toll odd hk H hy
  omega

theorem Separated.cost (odd:2<p) (ha:0<a) (hk:0<k)
    (H:Feasible p (a+k) n z) (E:Separated p a (a+k) z):
    ∃D,0<D ∧ Feasible p a (a+D) z ∧ Short p a D z ∧ a+D+heightIndex p k≤n:=by
  obtain ⟨d,_,P,S,B⟩:=(E.bounded odd hk H).cost odd ha hk H
  exact ⟨_,Nat.succ_pos d,P,S,B⟩

theorem Separated.rebuild (odd:2<p) (ha:0<a) (hk:0<k)
    (H:Feasible p (a+k) n z) (E:Separated p a (a+k) z):
    ∃D,0<D ∧ Splits p a k D n:=by
  obtain ⟨d,_,P,S,B⟩:=(E.bounded odd hk H).cost odd ha hk H
  have K:k≤heightIndex p k:=by
    rcases (show 1≤k from hk).eq_or_lt with J|K
    · subst k
      rw [onePrice odd]
      decide
    have:=odd_index K odd
    omega
  have C:Block p a (a+(d+1)):=⟨d,by omega,z,P,S⟩
  obtain ⟨w,W,T,R⟩:=(splitting (d:=d) hk K).mpr ⟨C,le_rfl⟩
  exact ⟨d+1,by omega,w,W.raise_height B,T,R⟩

theorem pair_iff (odd:2<p) (ha:0<a) (hk:0<k):
    (∃z,Feasible p (a+k) n z ∧ Separated p a (a+k) z) ↔ ∃D,0<D ∧ Splits p a k D n:=by
  constructor
  · rintro ⟨z,H,E⟩
    exact E.rebuild odd ha hk H
  rintro ⟨_,_,z,H,E,S⟩
  exact ⟨z,H,((Almost.weaken E).pairCut S).separated⟩

#print axioms Separated.cost
#print axioms pair_iff

end Divide

end Chain

end Torus
