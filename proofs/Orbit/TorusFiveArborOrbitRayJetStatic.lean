import TorusFiveArborOrbitRayJetPair

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {D:Derivation K (Plane K) (Plane K)} {x y:Bool→K}
  {I:Type} [Fintype I] {w₀:I→Bool→K} {p r s:ℕ}

variable {J:Type} [Fintype J] {a b v₀ g:J→Plane K}

def Weak (F:Plane K) (D:Derivation K (Plane K) (Plane K)) (g a:J→Plane K) (s:ℕ):Prop:=
  ∀i<s,F∣pair a (strand D g i)

def Static (F:Plane K) (D:Derivation K (Plane K) (Plane K)) (g:J→Plane K) (s:ℕ):Prop:=
  ∀a,Weak F D g a s → F∣pair a (strand D g s)

theorem Static.invariant (L:Static F D g s) (DF:D F=0) (A:Weak F D g a s):
    Weak F D g (dual D a) s:=by
  intro i hi
  have E:=derivative_dvd DF (A i hi)
  rw [derivative_strand] at E
  have B:F∣pair a (strand D g (i+1)):=by
    rcases (show i+1≤s from hi).eq_or_lt with h|h
    · rw [h];exact L a A
    exact A _ h
  exact (dvd_add_left B).mp E

theorem Static.all (L:Static F D g s) (DF:D F=0) (A:Weak F D g a s)
    (n:ℕ):F∣pair a (strand D g n):=by
  induction n generalizing a with
  | zero=>
    by_cases E:s=0
    · rw [←E];exact L a A
    exact A _ (by omega)
  | succ n ih=>
    have H:=derivative_dvd DF (ih A)
    rw [derivative_strand] at H
    exact (dvd_add_right (ih (L.invariant DF A))).mp H

def combine (c:J→K) (g:J→Plane K):Plane K:=∑i,c i • g i

theorem specialization (D:Derivation K (Plane K) (Plane K)) (a g:J→Plane K)
    (x:Bool→K) (n:ℕ):eval x (jet D n (combine (fun i=>eval x (a i)) g))=
      eval x (pair a (strand D g n)):=by
  unfold pair combine
  rw [map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_C_mul,map_mul,eval_C,map_mul,strand]

structure Independent (g:J→Plane K) (m:ℕ):Prop where
  size:∀i,(g i).totalDegree≤m
  free:∀c:J→K,combine c g=0→∀i,c i=0

theorem Independent.low (A:Independent g m) (c:J→K):
    (combine c g).totalDegree≤m:=by
  apply totalDegree_finsetSum_le
  intro i _
  rw [smul_eq_C_mul]
  exact (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact A.size i)

theorem Static.null [CharP K p] (H:Static F D g s) (DF:D F=0) (A:Weak F D g a s)
    (pF:Prime F) (X:eval x F=0) (R:Regular D x) (Y:Independent g m)
    (B:m<F.totalDegree) (h:F.totalDegree*m<p) (i:J):
    eval x (a i)=0:=by
  let c (i:J):=eval x (a i)
  have V:Vanishes D (combine c g) x p:=by
    intro n _
    rw [show c=(fun i=>eval x (a i)) from rfl,specialization]
    obtain ⟨U,E⟩:=H.all DF A n
    rw [E,map_mul,X,zero_mul]
  apply Y.free c _ i
  have Dv:=single_contact (by omega : 0<p) (le_refl p) pF DF X R V
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Y.low c)) h)
  by_contra v
  exact B.not_ge ((deg_dvd v Dv).trans (Y.low c))

end
end Torus.OrbitRay.Jet
