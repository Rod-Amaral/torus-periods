import TorusFiveArborTangentSelect
namespace Torus.Pencil.Arbor.Depth.Tangent
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {S : ZMod p → Finset (ZMod p)} {C D : ZMod p}
variable {a₁ r₁ : ZMod p → ZMod p}
local instance : Fact (Nat.Prime 5):=⟨by decide⟩
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan

theorem allocate (E:Exact p m ((y:ℤ)-x)) (V:(p:ℤ)^(m+t)∣z y-z x) (c:ℕ):
    ∃i≤c,∃r:F,(r≠0 ∨ i=c) ∧ Full p m (i+t) z r x y:=by
  rw [add_comm,pow_add] at V
  obtain ⟨u,Q⟩:=V
  obtain ⟨⟨d,r⟩,A,L⟩:=some_class E (dvd_mul_right _ u) c
  obtain ⟨R,B⟩:=allowed_iff.mp A
  change d<c+1 at R
  change r≠0 ∨ d+1=c+1 at B
  change matchAt p d m r ((y:ℤ)-x) ((p:ℤ)^m*u) at L
  refine ⟨d,by omega,r,B.imp_right (fun P=>by omega),E,?_⟩
  rw [matchAt,show m+1+(d+t)=t+(m+1+d) by omega,pow_add _ t,add_comm d t,pow_add _ t,
    Q,mul_assoc,mul_assoc ((p:ℤ)^t) _ _,mul_assoc ((p:ℤ)^t) _ _]
  exact L.mul_left'


theorem beyond (V:Full p m t z 0 x y) : (p:ℤ)^(m+(t+1))∣z y-z x:=by
  have E:=Int.modEq_iff_dvd.mp V.2
  rw [←neg_sub,dvd_neg]
  simpa [show m+1+t=m+(t+1) by omega] using E

theorem stable (H:Feasible p (m+1) n z) (K:Prefix p (m+1) m z)
    (X:x<p^m) (U:¬Blocked m (paint p m z) x)
    (N:β≠α) (V:paint p m z x β=paint p m z x α):
    (p:ℤ)^(m+(m+1))∣z (slot p m x β)-z (slot p m x α):=by
  have D:(p:ℤ)^(m+1)∣z (slot p m x β)-z (slot p m x α):=
    equal_tint (K _ (slot_lt X _) _ (slot_lt X _)) V
  obtain ⟨j,J,r,R,W⟩:=allocate (slot_exact N) D m
  by_cases L:j=m
  · subst j
    have E:=Int.modEq_iff_dvd.mp W.2
    have B:(p:ℤ)^(m+(m+1))∣(p:ℤ)^(m+1)*r.val*((slot p m x β:ℤ)-slot p m x α):=by
      obtain ⟨v,Q⟩:=W.1.1
      exact ⟨r.val*v,by rw [Q,pow_add];ring⟩
    have Q:=dvd_sub B ((pow_dvd_pow _ (by omega:m+(m+1)≤m+1+(m+1))).trans E)
    rw [sub_sub_cancel] at Q
    exact Q
  exact (U ⟨m-(j+1),by omega,Torus.Chain.Canopy.Last.missing H (asTogether K) X (slot_lt X β) W
    (R.resolve_right L) (by omega) (by omega)⟩).elim

end Torus.Pencil.Arbor.Depth.Tangent
