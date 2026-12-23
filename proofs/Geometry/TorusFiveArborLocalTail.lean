import TorusFiveArborLocalProject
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

open Orders Peaks
theorem DeepAt.silent (E:DeepAt p a (a+(b+1)) D z x)
    (I:Within p b 0 a z w x):Silent p b D w:=by
  obtain ⟨v,V,Q⟩:=E.extend
  have E' (u:ℕ):x≡x+p^a*u [MOD p^a]:=by
    simp [Nat.ModEq,Nat.add_mod]
  apply V.silent (x:=x)
  refine ⟨I.1,?_⟩
  intro i hi j hj
  rw [Q _ (E' i),Q _ (E' j)]
  exact I.2 _ hi _ hj

theorem DeepAt.tail (H:Feasible p (a+(b+1)) (a+D+h) z)
    (E:DeepAt p a (a+(b+1)) D z x) (X:x<p^a):
    ∃v,Feasible p (b+1) h v ∧ Within p b D a z v x:=by
  rw [show a+D+h=h+D+a by omega] at H
  obtain ⟨w,W,I⟩:=Orders.sectionGraph H X
  obtain ⟨m,v,R⟩:=mute (.inr (by omega)) W (E.silent I)
  have N:m=h:=by have:=R.cost;omega
  subst m
  obtain ⟨u,hu,G⟩:=R.data
  have Z:u=0:=by simpa using hu
  subst u
  simp only [Nat.sub_zero,pow_zero,one_mul,zero_add,add_zero] at G
  refine ⟨v,R.graph,X,?_⟩
  intro i hi j hj
  rw [I.2 i hi j hj,G _ hi _ hj,zero_add,add_comm D a,pow_add,mul_assoc]

theorem DeepAt.toll (odd:2<p) (hk:0<k) (H:Feasible p (a+k) n z)
    (E:DeepAt p a (a+k) D z x) (X:x<p^a):a+D+heightIndex p k≤n:=by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  have A:=H.raise_height (show n≤a+D+(n-(a+D)) by omega)
  obtain ⟨w,W,_⟩:=E.tail A X
  have:=lower odd hk W
  have:=W.high_odd odd
  omega

theorem Almost.toll (odd:2<p) (ha:0<a) (hk:0<k) (H:Feasible p (a+k) n z)
    (E:Almost p a (a+k) D z):a+D+heightIndex p k≤n:=by
  have X:1<p^a:=one_lt_pow₀ (prime p).one_lt ha.ne'
  rcases E _ (show 0<p^a by omega) _ X (by decide) with K|K
  · exact K.toll odd hk H (by omega)
  exact K.toll odd hk H X

#print axioms DeepAt.tail
#print axioms Almost.toll

end Divide

end Chain

end Torus
