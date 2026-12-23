import TorusFiveArborChoiceProject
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

/-- The comparison has no prescribed bound on the number of digits. -/
def Available (p a m:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<p^a,∃u<p^m,x≡u [MOD p^a] ∧ ∀y<p^a,x≠y → Shallower p a m z x y →
    ∃d,DeepAt p a m d z y ∧
      ∀j<a,Exact p j ((y:ℤ)-x) → ¬(p:ℤ)^(j+d) ∣ z y-z u

omit [Fact p.Prime] in
theorem Choices.available (E:Choices p a m D z):Available p a m z:=by
  intro x hx
  obtain ⟨u,hu,X,B⟩:=E _ hx
  refine ⟨u,hu,X,?_⟩
  intro y hy xy R
  obtain ⟨d,_,Q,T⟩:=B _ hy xy R
  exact ⟨d,Q,T⟩

theorem Available.bound (odd:2<p) (hk:0<k)
    (H:Feasible p (a+k) n z) (E:Available p a (a+k) z):
    Choices p a (a+k) (n-(a+heightIndex p k)) z:=by
  intro x hx
  obtain ⟨u,hu,X,B⟩:=E _ hx
  refine ⟨u,hu,X,?_⟩
  intro y hy xy R
  obtain ⟨d,Q,T⟩:=B _ hy xy R
  have K:=Q.toll odd hk H hy
  exact ⟨d,by omega,Q,T⟩

theorem Choices.positive (ha:0<a) (H:Feasible p m n z)
    (E:Choices p a m D z) (am:a≤m):0<D:=by
  obtain ⟨w,W⟩:=E.pick H.lip
  by_contra! L
  have K:1<p^a:=one_lt_pow₀ (prime p).one_lt ha.ne'
  have Q:Exact p 0 ((↑(1:ℕ):ℤ)-↑(0:ℕ)):=by
    simp [Exact]
    exact (Nat.prime_iff_prime_int.mp (prime p)).not_dvd_one
  have G:=W.short am 0 (by omega) 1 K 0 ha Q
  rw [show D=0 by omega] at G
  exact G (W.lip Q.1)

theorem Available.rebuild (odd:2<p) (ha:0<a) (hk:0<k)
    (H:Feasible p (a+k) n z) (E:Available p a (a+k) z):
    ∃D,0<D ∧ n=a+D+heightIndex p k ∧ Splits p a k D n:=by
  have T:=E.bound odd hk H
  have K:k≤heightIndex p k:=by
    rcases (show 1≤k from hk).eq_or_lt with J|J
    · subst k
      rw [onePrice odd]
      decide
    have:=odd_index J odd
    omega
  have P:=T.positive ha H (by omega)
  obtain ⟨d,Q⟩:=Nat.exists_eq_succ_of_ne_zero P.ne'
  rw [Q] at T
  have B:n=a+(d+1)+heightIndex p k:=by omega
  refine ⟨d+1,by omega,B,?_⟩
  rw [B]
  exact (splitting (d:=d) hk K).mpr ⟨T.block H (by omega),le_rfl⟩

theorem available_iff (odd:2<p) (ha:0<a) (hk:0<k):
    (∃z,Feasible p (a+k) n z ∧ Available p a (a+k) z) ↔ ∃D,0<D ∧ Splits p a k D n:=by
  constructor
  · rintro ⟨z,H,E⟩
    obtain ⟨d,I,_,B⟩:=E.rebuild odd ha hk H
    exact ⟨d,I,B⟩
  rintro ⟨_,_,z,H,E,S⟩
  exact ⟨z,H,(((Almost.weaken E).pairCut S).choices (by omega)).available⟩

#print axioms Available.rebuild
#print axioms available_iff

end Divide

end Chain

end Torus
