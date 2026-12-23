import TorusFiveArborOrbitRayJetPartial

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {D:Derivation K (Plane K) (Plane K)} {x y:Bool→K}
  {I:Type} [Fintype I] {w₀:I→Bool→K} {p r s:ℕ}

variable {J:Type} [Fintype J] {a b v₀ g:J→Plane K}

def pair (a b:J→Plane K):Plane K:=∑i,a i*b i

def dual (D:Derivation K (Plane K) (Plane K)) (a:J→Plane K) (i:J):Plane K:=D (a i)

def strand (D:Derivation K (Plane K) (Plane K)) (g:J→Plane K) (n:ℕ) (i:J):Plane K:=
  jet D n (g i)

def sweep (a b:J→Plane K) (v:J→Plane K) (i:J):Plane K:=
  pair a v*b i-pair b v*a i

theorem pair_scale (a b g:J→Plane K) (U V:Plane K):
    pair (fun i=>U*b i-V*a i) g=U*pair b g-V*pair a g:=by
  simp only [pair,Finset.mul_sum,←sum_sub_distrib,mul_assoc,sub_mul]

theorem paired_sweep (a b v g:J→Plane K):
    pair (sweep a b v) g=pair a v*pair b g-pair b v*pair a g:=pair_scale ..

theorem sweep_zero (a v:J→Plane K):sweep a a v=0:=by
  funext i
  simp [sweep]

theorem pair_degree (A:∀i,(a i).totalDegree≤m) (B:∀i,(b i).totalDegree≤n):
    (pair a b).totalDegree≤m+n:=by
  apply totalDegree_finsetSum_le
  exact fun i _=>(totalDegree_mul ..).trans (Nat.add_le_add (A i) (B i))

theorem sweep_degree (A:∀i,(a i).totalDegree≤m) (B:∀i,(b i).totalDegree≤m)
    (V:∀i,(v₀ i).totalDegree≤n) (j:J):(sweep a b v₀ j).totalDegree≤m+n+m:=by
  apply (totalDegree_sub ..).trans
  exact max_le ((totalDegree_mul ..).trans (Nat.add_le_add (pair_degree A V) (B j)))
    ((totalDegree_mul ..).trans (Nat.add_le_add (pair_degree B V) (A j)))

theorem derivative_pair (D:Derivation K (Plane K) (Plane K)) (a b:J→Plane K):
    D (pair a b)=pair (dual D a) b+pair a (dual D b):=by
  simp only [pair,map_sum,dual,Derivation.leibniz,smul_eq_mul,←sum_add_distrib]
  exact sum_congr rfl fun _ _=>by ring

theorem derivative_strand (D:Derivation K (Plane K) (Plane K))
    (a g:J→Plane K) (n:ℕ):
    D (pair a (strand D g n))=
    pair (dual D a) (strand D g n)+pair a (strand D g (n+1)):=by
  rw [derivative_pair]
  simp only [pair,dual,strand,jet_succ]

theorem derivative_dvd (DF:D F=0) (dv:F∣H):F∣D H:=by
  obtain ⟨B,rfl⟩:=dv
  exact ⟨D B,by rw [D.leibniz,smul_eq_mul,smul_eq_mul,DF,mul_zero,add_zero]⟩

end
end Torus.OrbitRay.Jet
