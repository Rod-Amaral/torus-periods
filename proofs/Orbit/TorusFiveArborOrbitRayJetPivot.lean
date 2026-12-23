import TorusFiveArborOrbitRayJetStatic

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {D:Derivation K (Plane K) (Plane K)} {x y:Bool→K}
  {I:Type} [Fintype I] {w₀:I→Bool→K} {p r s:ℕ}

variable {J:Type} [Fintype J] {a b v₀ g:J→Plane K}

structure PivotSet (F:Plane K) (D:Derivation K (Plane K) (Plane K))
    (g:J→Plane K) (r m:ℕ) where
  S:Finset J
  cnt:S.card=r
  col:J→J→Plane K
  killed:∀i∈S,col i=0
  pivot:∀i∉S,¬F∣col i i
  off:∀i j,j∉S→i≠j→col i j=0
  exacts:∀i,∀n<r,pair (col i) (strand D g n)=0
  cover:∀v:J→Plane K,(∀i,F∣pair (col i) v)→∀a,Weak F D g a r→F∣pair a v
  low:∀i j,(col i j).totalDegree≤m

theorem pair_zero (v:J→Plane K):pair (0:J→Plane K) v=0:=by simp [pair]

theorem pair_unit (v:J→Plane K) (i:J):
    pair (fun j=>if i=j then 1 else 0) v=v i:=by simp [pair]

def seed (pF:Prime F) (D:Derivation K (Plane K) (Plane K)) (g:J→Plane K):
    PivotSet F D g 0 0 where
  S:=∅
  cnt:=rfl
  col i j:=if i=j then 1 else 0
  killed:=by simp
  pivot:=by
    intro i _
    simp only [ite_true]
    exact fun d=>pF.not_isUnit (isUnit_of_dvd_one d)
  off:=by intro i j _ h;simp [h]
  exacts:=by simp
  cover:=by
    intro v h a _
    simp only [pair_unit] at h
    exact dvd_sum fun i _=>dvd_mul_of_dvd_right (h i) _
  low:=by intro i j;split<;>simp

theorem PivotSet.not_static [CharP K p] (pF:Prime F) (DF:D F=0) (Y:Independent g n)
    (B:n<F.totalDegree) (h:F.totalDegree*n<p) (inj:Function.Injective w₀)
    (X:∀i,eval (w₀ i) F=0) (A:∀i,Regular D (w₀ i))
    (L:F.totalDegree*m<Fintype.card I) (C:r<Fintype.card J)
    (U:PivotSet F D g r m):¬Static F D g r:=by
  intro H
  obtain ⟨i,_,v⟩:=exists_mem_notMem_of_card_lt_card
    (show U.S.card<(univ:Finset J).card by rw [U.cnt,card_univ];exact C)
  have E:Weak F D g (U.col i) r:=fun k hk=>by rw [U.exacts _ k hk];exact dvd_zero _
  have W:=bezout pF (U.pivot i v) inj X (fun j=>H.null DF E pF (X j) (A j) Y B h i)
  exact L.not_ge (W.trans (Nat.mul_le_mul_left _ (U.low i i)))

theorem PivotSet.choose (U:PivotSet F D g r m) (N:¬Static F D g r):
    ∃i,¬F∣pair (U.col i) (strand D g r):=by
  by_contra! h
  exact N (U.cover _ h)

end
end Torus.OrbitRay.Jet
