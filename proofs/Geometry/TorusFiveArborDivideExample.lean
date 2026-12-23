import TorusFiveArborDivideOverlap
import TorusFiveArborDivideLast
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

theorem cut729 (H:Feasible 3 6 14 z) (A:0<a) (B:a<6)
    (E:Deep 3 a 6 D z) (S:Short 3 a D z):
    a=5 ∧ D=7 ∧ Feasible 3 5 12 z ∧ Short 3 5 7 z:=by
  have P:Feasible 3 a (a+D) z:=project H B.le E S
  have Q:a=5:=by
    by_contra! R
    have U:6=a+(6-a):=by omega
    rw [U] at H E
    exact noTernarySeparation A (by omega) (by omega) H (by omega) E S
  subst a
  have:=ternaryPrefix (by decide:3≤5) P S
  have L:=toll (a:=5) (k:=1) (by decide:2<3) (by decide) H E
  rw [onePrice (by decide:2<3)] at L
  have R:D=7:=by omega
  subst D
  exact ⟨rfl,rfl,P,S⟩

theorem test729 :
    (∃z,Feasible 3 6 14 z ∧ DecidedBy 3 6 5 12 z) ↔
      ∃z,Feasible 3 5 12 z ∧ ∃s:ZMod 3,∀x<243,load 5 6 s z x=0:=
  repeat_iff (a:=5) (d:=6) (by decide:2<3)

theorem anyCut729 :
    (∃a,0<a ∧ a<6 ∧ ∃D,∃z,Feasible 3 6 14 z ∧ Deep 3 a 6 D z ∧ Short 3 a D z) ↔
      ∃z,Feasible 3 5 12 z ∧ ∃s:ZMod 3,∀x<243,load 5 6 s z x=0:=by
  constructor
  · rintro ⟨a,A,B,D,z,H,E,S⟩
    obtain ⟨_,_,P,T⟩:=cut729 H A B E S
    exact ⟨z,P,0,(short_iff (d:=6) z).mp T⟩
  intro Q
  obtain ⟨z,H,C⟩:=test729.mpr Q
  exact ⟨5,by decide,by decide,7,z,H,lastDeep (a:=5) (D:=7) C,
    (reverse (a:=5) (D:=7) (by decide:2<3) H C).2⟩

theorem repeat729 (H:Feasible 3 6 14 z) (A:0<a) (B:a<6)
    (E:Deep 3 a 6 D z) (S:Short 3 a D z):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨_,_,P,T⟩:=cut729 H A B E S
  exact shorter729 P ((short_iff (d:=6) z).mp T)

theorem testFourth (odd:2<p) :
    (∃z,Feasible p 4 9 z ∧ DecidedBy p 4 3 7 z) ↔
      ∃z,Feasible p 3 7 z ∧ ∃s:ZMod p,∀x<p^3,load 3 3 s z x=0:=
  repeat_iff (a:=3) (d:=3) odd

#print axioms anyCut729
#print axioms repeat729
#print axioms testFourth

end Divide

end Chain

end Torus
