import TorusFiveArborOrbitRayJetPivot

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {D:Derivation K (Plane K) (Plane K)} {x y:Bool→K}
  {I:Type} [Fintype I] {w₀:I→Bool→K} {p r s:ℕ}

variable {J:Type} [Fintype J] {a b v₀ g:J→Plane K}

theorem pair_rhs (a b v:J→Plane K) (U V:Plane K):
    pair a (fun i=>U*b i-V*v i)=U*pair a b-pair a v*V:=by
  simp only [pair,Finset.mul_sum,Finset.sum_mul,←sum_sub_distrib]
  exact sum_congr rfl fun _ _=>by ring

theorem PivotSet.cover_sweep (pF:Prime F) (U:PivotSet F D g r m) (i:J)
    (A:¬F∣pair (U.col i) (strand D g r)) (v:J→Plane K)
    (E:∀j,F∣pair (sweep (U.col i) (U.col j) (strand D g r)) v)
    (a:J→Plane K) (h:Weak F D g a (r+1)):F∣pair a v:=by
  let R:=strand D g r
  let V (j:J):=pair (U.col i) R*v j - pair (U.col i) v*R j
  have B (j:J):F∣pair (U.col j) V:=by
    unfold V
    rw [pair_rhs]
    have K:=E j
    rw [paired_sweep] at K
    exact K
  have L:=U.cover V B a (fun k hk=>h _ (by omega))
  unfold V at L
  rw [pair_rhs] at L
  have P:F∣pair (U.col i) R*pair a v:=
    (dvd_sub_left (dvd_mul_of_dvd_left (h r (by omega)) (pair (U.col i) v))).mp L
  exact (pF.dvd_or_dvd P).resolve_left A

def PivotSet.advance (pF:Prime F) (U:PivotSet F D g r m) (i:J)
    (A:¬F∣pair (U.col i) (strand D g r))
    (W:∀j,(strand D g r j).totalDegree≤n):PivotSet F D g (r+1) (m+n+m) where
  S:=insert i U.S
  cnt:=by
    have X:i∉U.S:=fun h=>A (by rw [U.killed i h,pair_zero];exact dvd_zero _)
    rw [card_insert_of_notMem X,U.cnt]
  col j:=sweep (U.col i) (U.col j) (strand D g r)
  killed:=by
    intro j h
    rcases mem_insert.mp h with e|e
    · rw [e,sweep_zero]
    rw [U.killed j e]
    funext l
    simp [sweep,pair_zero]
  pivot:=by
    intro j h
    simp only [mem_insert,not_or] at h
    rw [sweep,U.off i j h.2 (Ne.symm h.1),mul_zero,sub_zero]
    exact fun d=>U.pivot j h.2 ((pF.dvd_or_dvd d).resolve_left A)
  off:=by
    intro j l h ne
    simp only [mem_insert,not_or] at h
    rw [sweep,U.off i l h.2 (Ne.symm h.1),U.off j l h.2 ne]
    simp
  exacts:=by
    intro j t ht
    rw [paired_sweep]
    rcases (show t≤r by omega).eq_or_lt with e|e
    · rw [e,mul_comm,sub_self]
    rw [U.exacts _ _ e,U.exacts _ _ e,mul_zero,mul_zero,sub_self]
  cover:=U.cover_sweep pF i A
  low j:=sweep_degree (U.low i) (U.low j) W

end
end Torus.OrbitRay.Jet
