import TorusFiveArborChoiceReject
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

def Covered (p a D:ℕ) (z:ℕ→ℤ):Prop:=
  ∃x<p^a, ∀u<p^(a+1),x≡u [MOD p^a] → Reject p a D z x u

theorem covered_iff (odd:2<p) (H:Feasible p (a+1) (a+D+2) z):
    Covered p a D z ↔ ¬Choices p a (a+1) D z:=by
  constructor
  · rintro ⟨x,hx,T⟩ E
    obtain ⟨u,hu,X,U⟩:=E x hx
    exact (reject_iff odd H hu X).mpr (T _ hu X) U
  intro N
  unfold Choices at N
  push Not at N
  obtain ⟨x,hx,T⟩:=N
  exact ⟨x,hx,fun u hu X=>(reject_iff odd H hu X).mp (T u hu X)⟩

theorem lastChoice_iff (odd:2<p):
    (∃z,Feasible p (a+1) (a+(d+1)+2) z ∧ ¬Covered p a (d+1) z) ↔
      Block p a (a+(d+1)):=by
  constructor
  · rintro ⟨z,H,N⟩
    exact (not_not.mp (mt (covered_iff odd H).mpr N)).block H (by omega)
  intro Q
  obtain ⟨z,H,T,S⟩:=(splitting (d:=d) (by decide:0<1) (by decide:1≤2)).mpr
    ⟨Q,(onePrice odd).le⟩
  exact ⟨z,H,fun N=>(covered_iff odd H).mp N (((Almost.weaken T).pairCut S).choices (by omega))⟩

omit [Fact p.Prime] in
theorem Reject.two (X:x<p^a) (Q:Reject p a D z x i):
    ∃y<p^a,x≠y ∧ ∃d,0<d ∧ d≤D ∧ ¬FixedClass p a (a+d) z x ∧
      ¬FixedClass p a (a+d) z y ∧
      ∃j<a,Exact p j ((y:ℤ)-x) ∧ (p:ℤ)^(j+d) ∣ z i-z y:=by
  obtain ⟨y,hy,N,R,c,C,_,T,j,J,A,L⟩:=Q
  exact ⟨y,hy,N,c+1,by omega,C,mt (fun B=>R _ ((lastClass X).mp B)) T,
    mt (lastClass hy).mp T,j,J,A,by rwa [←add_assoc]⟩

theorem earlyBlocked729 (H:Feasible 3 6 14 z) (A:0<a) (B:a≤4):
    ¬Available 3 a 6 z:=by
  intro E
  have U:6=a+(6-a):=by omega
  rw [U] at H E
  obtain ⟨_,_,_,_,W,Q,S⟩:=E.rebuild (by decide) A (by omega:0<6-a) H
  exact noTernarySeparation A (by omega) (by omega) W (by omega) Q S

theorem choice729 :
    (∃z,Feasible 3 6 14 z ∧ ¬Covered 3 5 7 z) ↔
      ∃z,Feasible 3 5 12 z ∧ ∃s:ZMod 3,∀x<243,load 5 6 s z x=0:=
  (lastChoice_iff (a:=5) (d:=6) (by decide:2<3)).trans (block_iff (d:=6))

theorem repeatChoice729 (H:Feasible 3 6 14 z) (N:¬Covered 3 5 7 z):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨w,W,_,Q⟩:=choice729.mp ⟨z,H,N⟩
  exact shorter729 W Q

#print axioms lastChoice_iff
#print axioms Reject.two
#print axioms earlyBlocked729
#print axioms choice729
#print axioms repeatChoice729

end Divide

end Chain

end Torus
