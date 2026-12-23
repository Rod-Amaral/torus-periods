import TorusFiveArborTiltTable
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

variable {s:ℕ}

/-- A table consists of k rows of p^a points each. Within a row the
    p-part of the height gains one digit over the column. -/
def Arranged (r s p a b k:ℕ):Prop:=
  ∃ g:Fin k×Fin (p^a)→Point, Cap (r*p^a) (s*p^b) g ∧
    (∀i x,(g (i,x)).1 ≡ (x.val:ℤ) [ZMOD (p:ℤ)^a]) ∧
    ∀i x y,∀d<a, (x.val:ℤ) ≡ (y.val:ℤ) [ZMOD (p:ℤ)^d] →
      (g (i,x)).2 ≡ (g (i,y)).2 [ZMOD (p:ℤ)^(d+1)]

theorem arranged_iff (hp:p.Prime) (hr:0<r) (hs:0<s) (co:(r*s).Coprime p):
    Arranged r s p a b (tau r s) ↔ tau (r*p^a) (s*p^b)=p^a*tau r s:=by
  constructor
  · rintro ⟨g,G,_⟩
    refine le_antisymm (amplify_bound hp hr hs co a b) ?_
    have h:Fintype.card (Fin (tau r s)×Fin (p^a))=p^a*tau r s:=by simp [mul_comm]
    let e:Fin (p^a*tau r s)≃(Fin (tau r s)×Fin (p^a)):=(Fintype.equivFinOfCardEq h).symm
    exact le_tau (Nat.mul_pos hr (Nat.pow_pos hp.pos)) ⟨fun i=>g (e i),
      fun _ _ _ ij ik jk=>G _ _ _ (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)⟩
  intro E
  obtain ⟨f,H⟩:=tau_spec (Nat.mul_pos hr (Nat.pow_pos hp.pos (n:=a)))
    (Nat.mul_pos hs (Nat.pow_pos hp.pos (n:=b)))
  have P:=saturatedPartition hr hp ((co.pow_right a).mul_right (co.pow_right b))
    H (by rw [Fintype.card_fin,E])
  obtain ⟨e,inj,_,X,Y⟩:=P.table
  exact ⟨fun w=>f (e w),fun _ _ _ ij ik jk=>H _ _ _ (inj.ne ij) (inj.ne ik) (inj.ne jk),X,Y⟩

/-- An exact criterion on a single prime exponent in the least period. -/
theorem period_table (hp:p.Prime) (hr:0<r) (ha:0<a) (co:r.Coprime p)
    (hm:1<r*p^a):
    (exactFormula (r*p^a)).factorization p≤b ↔
      ∀s∈(period r).divisors,Arranged r s p a b (tau r s):=by
  obtain ⟨L,D⟩:=formula_period _ hm
  rw [←amplification_iff hp hr ha co hm L.1 D]
  unfold Amplifies
  exact forall_congr' fun s=>forall_congr' fun h=>(arranged_iff hp hr
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h).1 (period_pos r))
      (divisor_coprime hp co h)).symm

#print axioms arranged_iff
#print axioms period_table

end Torus.Projection
