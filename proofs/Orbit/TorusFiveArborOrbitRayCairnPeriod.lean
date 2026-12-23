import TorusFiveArborOrbitRayCairnWidth
namespace Torus.Duplex.Ridge.Cairn
open Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l R h s K M N:ℕ} [Fact q.Prime]
set_option exponentiation.threshold 1250000




theorem price (D:16≤d) (Q:d^600000≤q) (W:3*q≤2^s)
    (J:R+8+4*((s+4)*(q/d)+2)≤2*q):Allow q R:=by
  apply permit (Mist.gains D Q W)
  · have H:=Nat.pow_le_pow_right (by omega:0<d) (by decide:5≤600000)
    have E:=Nat.pow_le_pow_left D 5
    norm_num at E
    omega
  unfold Flare.loss
  nlinarith only [J]

def rate (q r:ℕ):ℕ:=2*q-q/r

theorem budget (P:0<r) (Q:Mist.floorQ (2*r)≤q):Allow q (rate q r):=by
  let s:=Nat.clog 2 (3*q)
  let d:=(2*s+16)*(2*r)
  have A:16≤d:=(show 16≤2*s+16 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have E:d^600000≤q:=Mist.log_room (Fact.out:q.Prime).pos (by decide) Q
  apply price A E (Nat.le_pow_clog Nat.prime_two.one_lt (3*q))
  have Y:d≤q:=(Nat.le_self_pow (by decide) _).trans E
  have H:1≤q/d:=Nat.div_pos Y (by omega)
  have L:(4*s+32)*(q/d)≤q/r:=by
    rw [Nat.le_div_iff_mul_le P,mul_right_comm,show (4*s+32)*r=d by unfold d;ring]
    exact Nat.mul_div_le _ _
  have B:=Nat.div_le_self q r
  change 2*q-q/r+8+4*((s+4)*(q/d)+2)≤2*q
  nlinarith only [H,L,Nat.sub_add_cancel (by omega:q/r≤2*q)]

theorem least (P:0<r) (Q:Mist.floorQ (2*r)≤q) (hp:p.Prime) (large:12*q+4≤p)
    (test:Halo.blocked q (rate q r) (p+1) (2^(widthBits q p-1)) (q^prefixBits q p)):
    IsLeast {M | SetPeriod (2*q*p) M} (answer q p) ∧
    ∀M, SetPeriod (2*q*p) M → answer q p∣M:=by
  have G:=budget P Q
  exact least_clog G hp Fact.out G.old large test

end Torus.Duplex.Ridge.Cairn
