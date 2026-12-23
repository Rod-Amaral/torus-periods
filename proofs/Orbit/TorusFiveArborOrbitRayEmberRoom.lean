import TorusFiveArborOrbitRayEmberScale
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

theorem enough (N:5≤n):load (5*n-1) (extra n)<2^(20*n):=by
  let h:=5*n-1
  let m:=extra n
  let t:=2^n
  have E:h+1≤t:=by unfold h t;have :=(scale N).1;omega
  have F₀:m+1≤t^4:=by
    unfold m t extra
    rw [←pow_mul,mul_comm n]
    have V:4*n+1≤2^(4*n):=(4*n).lt_two_pow_self
    omega
  have D:h≤t:=by omega
  have H:h+m*h≤t^4*t:=by
    rw [add_comm,←add_one_mul]
    exact Nat.mul_le_mul F₀ D
  have P:1≤t:=by omega
  have A:h^3≤t^7:=(Nat.pow_le_pow_left D 3).trans (Nat.pow_le_pow_right P (by decide))
  have B:m≤t^7:=le_trans (show m≤t^4 by omega) (Nat.pow_le_pow_right P (by decide))
  have C:(h+m*h)*(h+1)*(h+1)≤t^7:=by
    apply (Nat.mul_le_mul (Nat.mul_le_mul H E) E).trans
    exact le_of_eq (by ring)
  have W:4*t^7<2^(20*n):=by
    unfold t
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  change load h m<_
  unfold load
  omega

omit [Fact q.Prime] in
theorem large (N:5≤n) (Q:2^(20*n)≤q):17≤q:=by
  have L:2^5≤q:=le_trans (Nat.pow_le_pow_right (by decide:0<2) (by omega)) Q
  omega

theorem scheme (N:5≤n) (Q:2^(20*n)≤q):
    ∃S:Fill.Scheme q,S.hot.card+1=2^S.size+(n-1) ∧ 2^S.size≤q:=by
  obtain ⟨A⟩:=frames (large N Q) ((affordable N).trans_le Q)
  obtain ⟨S,V,I⟩:=A.scheme (by omega) ((enough N).trans_le Q)
  exact ⟨S,V,le_trans (Nat.pow_le_pow_right (by decide:0<2) (by omega)) Q⟩

end
end Torus.Duplex.Dusk
