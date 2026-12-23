import TorusFiveArborPairProject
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

theorem PairCut.nonzero (ha:0<a) (H:Feasible p m n z)
    (E:PairCut p a m D z):0<D:=by
  by_contra! L
  have K:1<p^a:=one_lt_pow₀ (prime p).one_lt ha.ne'
  have Q:Exact p 0 ((↑(1:ℕ):ℤ)-↑(0:ℕ)):=by
    simp [Exact]
    exact (Nat.prime_iff_prime_int.mp (prime p)).not_dvd_one
  have G:=E.short 0 (by omega) 1 K 0 ha Q
  rw [show D=0 by omega] at G
  exact G (H.lip Q.1)

theorem PairCut.trim (ha:0<a) (H:Feasible p m n z) (E:PairCut p a m D z):
    ∃d,d+1≤D ∧ PairCut p a m (d+1) z ∧ ∃u<p^a, DeepAt p a m (d+1) z u:=by
  induction D with
  | zero=>exact False.elim ((E.nonzero ha H).false)
  | succ c ih=>
    by_cases Q:∃u<p^a,DeepAt p a m (c+1) z u
    · exact ⟨c,le_rfl,E,Q⟩
    have B:PairCut p a m c z:=by
      intro x hx y hy xy
      obtain ⟨d,I,S,K⟩:=E _ hx _ hy xy
      refine ⟨d,?_,S,K⟩
      by_contra! L
      have W:d=c+1:=by omega
      subst d
      rcases K with V|V
      · exact Q ⟨_,hx,V⟩
      exact Q ⟨_,hy,V⟩
    obtain ⟨d,L,P,T⟩:=ih B
    exact ⟨d,by omega,P,T⟩

theorem PairCut.split (ha:0<a)
    (H:Feasible p (a+k) n z) (E:PairCut p a (a+k) D z):
    ∃d,d+1≤D ∧ Feasible p a (a+(d+1)) z ∧ Short p a (d+1) z ∧
      ∃u<p^a,DeepAt p a (a+k) (d+1) z u:=by
  obtain ⟨d,L,P,T⟩:=E.trim ha H
  exact ⟨d,L,P.project H (by omega),P.short,T⟩

theorem PairCut.cost (odd:2<p) (ha:0<a) (hk:0<k)
    (H:Feasible p (a+k) n z) (E:PairCut p a (a+k) D z):
    ∃d,d+1≤D ∧ Feasible p a (a+(d+1)) z ∧ Short p a (d+1) z ∧
      a+(d+1)+heightIndex p k≤n:=by
  obtain ⟨d,L,P,S,_,X,T⟩:=E.split ha H
  exact ⟨d,L,P,S,T.toll odd hk H X⟩

#print axioms PairCut.split
#print axioms PairCut.cost

end Divide

end Chain

end Torus
