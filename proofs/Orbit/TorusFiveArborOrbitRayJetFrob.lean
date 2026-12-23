import TorusFiveArborOrbitRayJetMany

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {D:Derivation K (Plane K) (Plane K)} {x y:Bool→K}
  {I:Type} [Fintype I] {w₀:I→Bool→K} {p r s:ℕ}

variable {J:Type} [Fintype J] {a b v₀ g:J→Plane K}

def join (a g:J→Plane K) (p:ℕ):Plane K:=pair a (fun i=>g i^p)

theorem shift_pair (E:pair a (strand D g n)=0):
    pair (dual D a) (strand D g n)= -pair a (strand D g (n+1)):=by
  apply eq_neg_of_add_eq_zero_left
  rw [←derivative_strand,E,map_zero]

theorem join_shift [CharP K p] (D:Derivation K (Plane K) (Plane K)) (a g:J→Plane K):
    D (join a g p)=join (dual D a) g p:=by
  unfold join
  rw [derivative_pair]
  simp [pair,dual,frob_kill (p:=p)]

theorem join_value [CharP K p] (fixed:∀z:K,z^p=z) (x:Bool→K)
    (Q:∀i<n,pair a (strand D g i)=0):
    eval x (jet D n (join a g p))=(-1)^n * eval x (pair a (strand D g n)):=by
  induction n generalizing a with
  | zero=>simp [join,pair,strand,jet_zero,fixed]
  | succ n ih=>
    have H (i) (hi:i<n):pair (dual D a) (strand D g i)=0:=by
      rw [shift_pair (Q i (by omega)),Q _ (by omega),neg_zero]
    rw [jet_shift,join_shift,ih H,shift_pair (Q n (by omega)),map_neg,pow_succ]
    ring

theorem ManyPoints.bound [CharP K p] (H:ManyPoints F w₀ p)
    (Y:Independent g 2) (C:Fintype.card J=6) (fixed:∀z:K,z^p=z):
    Fintype.card I*5≤F.totalDegree*(62+26*F.totalDegree+p*2):=by
  obtain ⟨a,A,B,i,E⟩:=H.contact5 Y C
  have P₁:=H.big
  have P₂:=H.small
  have V (t:I):Vanishes (along F) (join a g p) (w₀ t) 5:=by
    intro j hj
    rw [join_value fixed _ (fun k (hk:k<j)=>B k (by omega)),B _ hj,map_zero,mul_zero]
  have O:¬F∣join a g p:=by
    rintro ⟨U,h⟩
    have X:=join_value fixed (w₀ i) B
    rw [h,killed (annihilate F),map_mul,H.zero,zero_mul] at X
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) E X.symm
  have R:=contact H.pos (by omega) H.prime O (annihilate F) H.inj H.zero H.ok V
  have W (i:J):(g i^p).totalDegree≤p*2:=
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (Y.size i))
  exact R.trans (Nat.mul_le_mul_left _ (pair_degree A W))

end
end Torus.OrbitRay.Jet
