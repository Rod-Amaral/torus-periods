import TorusFiveArborLastBlocks
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

open Torus.Pencil.Arbor.Depth

omit [Fact p.Prime] in
theorem spread_in (U:u<p^t) (X:x<p^m):u+p^t*x<p^(m+t):=by
  rw [add_comm m,pow_add]
  have V:=Nat.mul_le_mul_left (p^t) (Nat.succ_le_of_lt X)
  rw [Nat.mul_succ] at V
  omega

omit [Fact p.Prime] in
theorem nest (u x t m:ℕ) (α:ZMod p):
    slot p (m+t) (u+p^t*x) α=u+p^t*slot p m x α:=by
  rw [slot,slot,pow_add];ring

theorem Good.zoom (O:2<p) (H:Feasible p (a+t+2) n z) (K:Prefix p (a+t+2) t z)
    (V:¬Prefix p (a+t+2) (t+1) z):
    ∃u<p^(t+1),∀x<p^a,Good p (a+(t+1)) (t+1) z (u+p^(t+1)*x):=by
  obtain ⟨u,U,n',w,_,P,D⟩:=firstZoom O H K V
  refine ⟨u,U,?_⟩
  intro x X
  obtain ⟨α,β,N,T⟩:=Good.start P O X
  refine ⟨α,β,N,?_⟩
  rw [nest,nest,D _ (slot_lt X α) _ (slot_lt X β),
    show a+(t+1)+(t+1+1)=2*(t+1)+(a+(0+1)) by omega,pow_add _ (2*(t+1))]
  exact mul_dvd_mul_left _ T

theorem higher (H:Feasible 3 (m+1) n z) (K:Prefix 3 (m+1) (m+t) z):
    ∃x<3^m,Good 3 m (m+t) z x:=by
  induction t generalizing z with
  | zero=>exact Three.guaranteed H K
  | succ t ih=>
    have F:Prefix 3 (m+1) (m+1) z:=fun _ X _ Y=>
      (pow_dvd_pow _ (by omega:m+1≤m+t.succ)).trans (K _ X _ Y)
    have Q:=quiet_prefix H.lip F
    let w:=Torus.Tree.cut 3 (m+1) z
    have X:Feasible 3 (m+1) n w:=(H.raise_height (Nat.le_succ n)).cut Q
    have D:Prefix 3 (m+1) (m+t) w:=by
      intro x hx y hy
      have U:=K x hx y hy
      rw [show m+t.succ=m+t+1 by omega,pow_succ',cut_diff H.lip Q hx hy] at U
      exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp U
    obtain ⟨x,L,α,β,N,T⟩:=ih X D
    refine ⟨x,L,α,β,N,?_⟩
    rw [cut_diff H.lip Q (slot_lt L α) (slot_lt L β),←Nat.add_assoc,pow_succ']
    exact mul_dvd_mul_left _ T

theorem universal (H:Feasible 3 (m+1) n z) (K:Prefix 3 (m+1) t z):
    ∃x<3^m,Good 3 m t z x:=by
  rcases le_or_gt m t with D|D
  · obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le D
    exact higher H K
  have D':t≤m:=D.le
  clear D
  induction D' using Nat.decreasingInduction with
  | self=>exact Three.guaranteed H K
  | of_succ t D ih=>
    by_cases V:Prefix 3 (m+1) (t+1) z
    · obtain ⟨x,X,α,β,N,A⟩:=ih V
      exact ⟨x,X,α,β,N,(pow_dvd_pow _ (by omega:m+(t+1)≤m+(t+1+1))).trans A⟩
    obtain ⟨a,E⟩:=Nat.exists_eq_add_of_le (show t+1≤m by omega)
    rw [add_comm] at E
    subst m
    obtain ⟨u,U,B⟩:=Good.zoom (a:=a) (by decide) H K V
    have P:0<3^a:=by positivity
    obtain ⟨α,β,N,A⟩:=B 0 P
    exact ⟨_,spread_in U P,α,β,N,(pow_dvd_pow _ (by omega:a+(t+1)+(t+1)≤a+(t+1)+(t+1+1))).trans A⟩

end Last

end Torus.Chain.Canopy
