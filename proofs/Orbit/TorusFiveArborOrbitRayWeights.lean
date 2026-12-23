import TorusFiveArborOrbitRaySupport
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable {K:Type} [Field K] {A B D M:K[X]} {f g:ℕ→K[X]}
variable {I:Type} [Fintype I] {t z u V:I→K} {H:I→I→K}
variable {L:ℕ} {h:I→Fin d × Fin d→K} {e:K}

def row (t z:I→K) (h:I→Fin d × Fin d→K) (i j:I):K:=
  ∑l:Fin d × Fin d,h i l*(t j^l.1.val*z j^l.2.val)

def Extra (z u:I→K) (s:ℕ) (h:I→Fin d × Fin d→K):Prop:=
  ∀a<s,∀l,∑i,u i*z i^a*h i l=0

theorem choose_weights [Fintype K] (t z:I→K) (h:I→Fin d × Fin d→K)
    (B:n*(s+d)+L+s*(d*d)<Fintype.card I):
    ∃u:I→K,(∃i,u i≠0) ∧ Kill t u L ∧ Vanish t z u n (s+d) ∧ Extra z u s h:=by
  let J:=(Fin n × Fin (s+d)) ⊕ Fin L ⊕ (Fin s × Fin d × Fin d)
  let G (i:I) (j:J):K:=j.elim (fun w=>z i^w.2.val*t i^w.1.val)
    (fun w=>w.elim (fun a=>t i^a.val) (fun v=>z i^v.1.val*h i v.2))
  obtain ⟨u,W,Y⟩:=kernel G (by simpa [J,←add_assoc] using B)
  refine ⟨u,W,fun a A=>Y (.inr (.inl ⟨a,A⟩)),?_,?_⟩
  · intro j J a A
    simp_rw [mul_assoc]
    exact Y (.inl (⟨a,A⟩,⟨j,J⟩))
  intro a A l
  simp_rw [mul_assoc]
  exact Y (.inr (.inr (⟨a,A⟩,l)))

theorem Extra.empty (E:Extra z u s h) (t:I→K):
    EmptyRow z u s (fun i j=>row t z h j i):=by
  intro a A i
  simp only [row,Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  simp_rw [←mul_assoc,←sum_mul,E a A l,zero_mul]

theorem Vanish.empty (P:Vanish t z u n (s+d)) (L:d≤n) (h:I→Fin d × Fin d→K):
    EmptyRow z u s (row t z h):=by
  intro a A i
  simp only [row,Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  have K:=P (a+l.2.val) (by omega) l.1.val (by omega)
  rw [←mul_zero (h i l),←K,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [pow_add]
  ring

theorem EmptyRow.mix (A:EmptyRow z u s H) {G:I→I→K} (B:EmptyRow z u s G) (e:K):
    EmptyRow z u s (fun i j=>H i j+e*G i j):=by
  intro a D i
  simp_rw [mul_add,mul_left_comm (_*_) e,sum_add_distrib,←Finset.mul_sum,A a D i,
    B a D i,mul_zero,add_zero]

end
end Torus.OrbitRay
