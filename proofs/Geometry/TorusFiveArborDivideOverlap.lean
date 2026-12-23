import TorusFiveArborDividePrice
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

def Overlap (p a m:ℕ) (z:ℕ→ℤ):Prop:=
  ∃D,Deep p a m D z ∧
  (∃x<p^a,∃y<p^a,∃j<a,Exact p j ((y:ℤ)-x) ∧ (p:ℤ)^(j+D)∣z y-z x) ∧
  ∃u<p^m,∃v<p^m,∃i,a≤ i ∧ i<m ∧ Exact p i ((v:ℤ)-u) ∧ Exact p (i+D) (z v-z u)

theorem overlap (odd:2<p) (hk:0<k) (H:Feasible p (a+k) n z)
    (Q:∀D,Deep p a (a+k) D z → ¬Short p a D z):Overlap p a (a+k) z:=by
  classical
  have B:∃D,¬Deep p a (a+k) (D+1) z:=by
    refine ⟨n,fun E=>?_⟩
    have:=toll odd hk H E
    omega
  let D:=Nat.find B
  have T:Deep p a (a+k) D z:=by
    cases L:Nat.find B with
    | zero=>
      unfold D
      rw [L]
      exact fun _ _ _ _ _ _ h=>H.lip h
    | succ d=>
      unfold D
      rw [L]
      exact not_not.mp (Nat.find_min B (by omega:d<Nat.find B))
  have U:=Q _ T
  have A:¬Deep p a (a+k) (D+1) z:=Nat.find_spec B
  unfold Short at U
  unfold Deep at A
  push Not at U A
  obtain ⟨x,hx,y,hy,i,I,X,Y⟩:=A
  have R:¬(p:ℤ)^(i+1)∣(y:ℤ)-x:=by
    intro V
    apply Y
    rw [show i+(D+1)=i+1+D by omega]
    exact T _ hx _ hy (i+1) (by omega) V
  have L:i<a+k:=by
    by_contra! h
    have:=((mod_nat.mp ((pow_dvd_pow _ h).trans X)).eq_of_lt_of_lt hx hy)
    exact R (by rw [this,sub_self];exact dvd_zero _)
  exact ⟨D,T,U,x,hx,y,hy,i,I,L,⟨X,R⟩,T _ hx _ hy _ I X,by rwa [add_assoc]⟩

theorem overlapOdd (odd:2<p) (ha:0<a) (hk:1<k)
    (H:Feasible p (a+k) n z) (tight:n≤2*(a+k)+1):Overlap p a (a+k) z:=
  overlap odd (by omega) H (fun _=>noSeparation odd ha hk H tight)

theorem overlapThree (ha:0<a) (hk:1<k) (big:6≤a+k)
    (H:Feasible 3 (a+k) n z) (tight:n≤2*(a+k)+2):Overlap 3 a (a+k) z:=
  overlap (by decide) (by omega) H (fun _=>noTernarySeparation ha hk big H tight)

theorem overlap729 (H:Feasible 3 6 14 z) (A:0<a) (B:a≤4):Overlap 3 a 6 z:=by
  have E:6=a+(6-a):=by omega
  rw [E] at H ⊢
  exact overlapThree A (by omega) (by omega) H (by omega)

#print axioms overlapOdd
#print axioms overlapThree
#print axioms overlap729

end Divide

end Chain

end Torus
