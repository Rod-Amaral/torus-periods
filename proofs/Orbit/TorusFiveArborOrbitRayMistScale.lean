import TorusFiveArborOrbitRayMistPeriod
namespace Torus.Duplex.Ridge.Mist
open Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l R h s K M N:ℕ} [Fact q.Prime]
set_option exponentiation.threshold 1250000


omit [Fact q.Prime] in
theorem log_cost (H:0<q) (k:ℕ) (P:0<k):
    (Nat.clog 2 (3*q))^k≤6*k^k*q:=by
  let s:=Nat.clog 2 (3*q)
  have C:0<s:=Nat.clog_pos Nat.prime_two.one_lt (by omega)
  have L:2^s≤6*q:=by
    obtain ⟨m,M⟩:=Nat.exists_eq_succ_of_ne_zero C.ne'
    have V:2^m<3*q:=Nat.pow_lt_of_lt_clog (show m<s by omega)
    rw [M,pow_succ]
    omega
  have E:s≤k*2^(s/k):=by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul P).mp (s/k).lt_two_pow_self).le
  calc
    _≤(k*2^(s/k))^k:=Nat.pow_le_pow_left E k
    _=k^k*2^(s/k*k):=by rw [mul_pow,←pow_mul]
    _≤k^k*(6*q):=Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_right (by decide:0<2) (Nat.div_mul_le_self s k)).trans L)
    _=6*k^k*q:=by ring

omit [Fact q.Prime] in
theorem log_room (H:0<q) (M:0<m) (Q:6*(18*r*(2*m))^(2*m)≤q):
    ((2*Nat.clog 2 (3*q)+16)*r)^m≤q:=by
  let s:=Nat.clog 2 (3*q)
  have C:0<s:=Nat.clog_pos Nat.prime_two.one_lt (by omega)
  have W:(2*s+16)*r≤18*r*s:=by
    nlinarith only [Nat.mul_le_mul_right r (show 2*s+16≤18*s by omega)]
  apply (Nat.pow_le_pow_iff_left (by decide:2≠0)).mp
  rw [←pow_mul,mul_comm m 2]
  calc
    _≤(18*r*s)^(2*m):=Nat.pow_le_pow_left W _
    _≤(18*r)^(2*m)*(6*(2*m)^(2*m)*q):=by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (log_cost H (2*m) (by omega))
    _=6*(18*r*(2*m))^(2*m)*q:=by rw [mul_pow (18*r) (2*m)];ring
    _≤q*q:=Nat.mul_le_mul_right _ Q
    _=q^2:=(sq _).symm

def floorQ (r:ℕ):ℕ:=6*(18*r*(2*600000))^(2*600000)

omit [Fact q.Prime] in
theorem adjust (P:0<r) (A:d=(2*s+16)*r) (E:d≤q):
    q-q/r+2*((s+4)*(q/d)+2)<q:=by
  have D:0<d:=by rw [A];positivity
  have L:1≤q/d:=Nat.div_pos E D
  have J:(2*s+16)*(q/d)≤q/r:=by
    rw [Nat.le_div_iff_mul_le P,mul_right_comm,←A]
    exact Nat.mul_div_le q d
  have :=Nat.sub_add_cancel (Nat.div_le_self q r)
  nlinarith

theorem relative_budget (P:0<r) (Q:floorQ r≤q):Flare.Budget q (q-q/r):=by
  let s:=Nat.clog 2 (3*q)
  let d:=(2*s+16)*r
  have A:16≤d:=(show 16≤2*s+16 by omega).trans (Nat.le_mul_of_pos_right _ P)
  have E:d^600000≤q:=log_room (Fact.out:q.Prime).pos (by decide) Q
  exact budget A E (Nat.le_pow_clog Nat.prime_two.one_lt (3*q))
    (adjust P (d:=d) rfl ((Nat.le_self_pow (by decide) _).trans E))

theorem relative_least (P:0<r) (Q:floorQ r≤q) (hp:p.Prime) (large:12*q+4≤p)
    (test:Halo.blocked q (q-q/r) (p+1) (2^(widthBits q p-1)) (q^prefixBits q p)):
    IsLeast {M | SetPeriod (2*q*p) M} (answer q p) ∧
    ∀M, SetPeriod (2*q*p) M → answer q p∣M:=by
  have G:=relative_budget P Q
  exact Flare.least_clog G hp Fact.out G.big large test

end Torus.Duplex.Ridge.Mist
