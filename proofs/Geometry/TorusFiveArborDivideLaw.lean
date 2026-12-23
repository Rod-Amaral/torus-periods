import TorusFiveArborDivideTail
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

def Splits (p a k D n:ℕ):Prop:=
  ∃z,Feasible p (a+k) n z ∧ Deep p a (a+k) D z ∧ Short p a D z

theorem splitting (hk:0<k) (kh:k≤h):
    Splits p a k (d+1) (a+(d+1)+h) ↔
      Block p a (a+(d+1)) ∧ heightIndex p k≤h:=by
  constructor
  · rintro ⟨z,H,E,S⟩
    refine ⟨⟨d,by omega,z,project H (by omega) E S,S⟩,(feasible_iff hk kh).mp ?_⟩
    obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨w,W,_⟩:=tail H E (x:=0) (Nat.pow_pos (prime p).pos)
    exact ⟨w,W⟩
  rintro ⟨⟨e,G,z,H,S⟩,L⟩
  have U:e=d:=by omega
  subst e
  obtain ⟨w,W⟩:=(feasible_iff hk kh).mpr L
  obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
  rw [←add_assoc] at H
  refine ⟨join p a (d+1) z w,?_,?_,?_⟩
  · rw [show a+(d+1)+b.succ=a+d+1+b+1 by omega]
    exact prepend H S W kh
  · intro x _ y _ i I A
    exact deep (d+1) W.lip I A
  intro x hx y hy i hi A
  unfold join
  rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,
    add_sub_add_right_eq_sub]
  exact S x hx y hy i hi A

theorem splitCost (hk:0<k) (kh:k≤h)
    (Q:Splits p a k (d+1) (a+(d+1)+h)) (hl:0<l) (t:ℕ):
    heightIndex p (t*a+l)≤t*(a+(d+1))+heightIndex p l:=by
  obtain ⟨⟨e,G,z,H,S⟩,_⟩:=(splitting hk kh).mp Q
  have U:e=d:=by omega
  subst e
  rw [←add_assoc] at H
  rw [←add_assoc a d 1]
  exact Chain.iterate H ((short_iff z).mp S) hl t

#print axioms splitting
#print axioms splitCost

end Divide

end Chain

end Torus
