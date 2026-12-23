import TorusFiveArborOrbitRayJetEliminate

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {D:Derivation K (Plane K) (Plane K)} {x y:Bool→K}
  {I:Type} [Fintype I] {w₀:I→Bool→K} {p r s:ℕ}

variable {J:Type} [Fintype J] {a b v₀ g:J→Plane K}

def fuel (h:ℕ):ℕ→ℕ
  | 0=>0
  | r+1=>fuel h r + (2+r*h) + fuel h r

theorem fuel5 (h:ℕ):fuel h 5=62+26*h:=by simp [fuel];ring

theorem fuel_le (h:ℕ) (e:n≤5):fuel h n≤62+26*h:=by
  rw [←fuel5]
  suffices Monotone (fuel h) from this e
  apply monotone_nat_of_le_succ
  intro i
  rw [fuel]
  omega

structure ManyPoints (F:Plane K) (w:I→Bool→K) (p:ℕ):Prop where
  pos:0<p
  prime:Prime F
  big:2<F.totalDegree
  small:F.totalDegree*2<p
  inj:Function.Injective w
  zero:∀i,eval (w i) F=0
  ok:∀i,Regular (along F) (w i)
  many:F.totalDegree*(64+31*F.totalDegree)<Fintype.card I

theorem ManyPoints.pivot [CharP K p] (H:ManyPoints F w₀ p)
    (Y:Independent g 2) (C:Fintype.card J=6) (U:PivotSet F (along F) g r (fuel F.totalDegree r))
    (hr:r≤5):∃i,¬F∣pair (U.col i) (strand (along F) g r):=by
  apply U.choose
  apply U.not_static H.prime (annihilate _) Y H.big H.small H.inj H.zero H.ok _ (by omega)
  apply lt_of_le_of_lt _ H.many
  exact Nat.mul_le_mul_left _ (by have :=fuel_le F.totalDegree hr;omega)

theorem ManyPoints.columns [CharP K p] (H:ManyPoints F w₀ p)
    (Y:Independent g 2) (C:Fintype.card J=6) (hr:r≤5):
    Nonempty (PivotSet F (along F) g r (fuel F.totalDegree r)):=by
  induction r with
  | zero=>exact ⟨seed H.prime _ _⟩
  | succ r ih=>
    obtain ⟨U⟩:=ih (by omega)
    obtain ⟨i,Z⟩:=H.pivot Y C U (by omega)
    have E (j:J):(strand (along F) g r j).totalDegree≤2+r*F.totalDegree:=
      (jet_degree F (g j) r).trans (Nat.add_le_add_right (Y.size j) _)
    exact ⟨U.advance H.prime i Z E⟩

theorem ManyPoints.contact5 [CharP K p] (H:ManyPoints F w₀ p)
    (Y:Independent g 2) (C:Fintype.card J=6):
    ∃a:J→Plane K,(∀j,(a j).totalDegree≤62+26*F.totalDegree) ∧
      (∀n<5,pair a (strand (along F) g n)=0) ∧
      ∃i,eval (w₀ i) (pair a (strand (along F) g 5))≠0:=by
  obtain ⟨U⟩:=H.columns Y C (le_refl 5)
  obtain ⟨i,Z⟩:=H.pivot Y C U le_rfl
  have B (j:J):=(U.low i j).trans (fuel_le F.totalDegree le_rfl)
  refine ⟨U.col i,B,U.exacts i,?_⟩
  by_contra! R
  have E:=bezout H.prime Z H.inj H.zero R
  have T (j:J):(strand (along F) g 5 j).totalDegree≤2+5*F.totalDegree:=
    (jet_degree F (g j) 5).trans (Nat.add_le_add_right (Y.size j) _)
  have D:=pair_degree B T
  exact H.many.not_ge (E.trans (Nat.mul_le_mul_left _ (D.trans (by omega))))

end
end Torus.OrbitRay.Jet
