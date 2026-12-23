import TorusFiveArborOrbitRayGaleCost
namespace Torus.Duplex.Ridge.Gale
open Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l R h s K M N:ℕ} [Fact q.Prime]
set_option exponentiation.threshold 1250000



theorem price (D:16≤d) (Q:d^600000≤q) (W:3*q≤2^s)
    (J:8*((s+4)*(q/d)+2)≤q):Drift.Rate q (rate q):=by
  apply full (Mist.gains D Q W)
  · have H:=Nat.pow_le_pow_right (by omega:0<d) (by decide:5≤600000)
    have E:=Nat.pow_le_pow_left D 5
    norm_num at E
    omega
  unfold Flare.loss
  nlinarith only [J]

theorem budget (P:4≤r) (Q:Mist.floorQ r≤q):Drift.Rate q (rate q):=by
  let s:=Nat.clog 2 (3*q)
  let d:=(2*s+16)*r
  have A:16≤d:=(show 16≤2*s+16 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have E:d^600000≤q:=Mist.log_room (Fact.out:q.Prime).pos (by decide) Q
  apply price A E (Nat.le_pow_clog Nat.prime_two.one_lt (3*q))
  have Z:=Mist.adjust (by omega:0<r) (d:=d) (s:=s) rfl
    ((Nat.le_self_pow (by decide) _).trans E)
  have L:=Nat.mul_div_le q r
  have N:=Nat.mul_le_mul_right (q/r) P
  change 8*((s+4)*(q/d)+2)≤q
  omega

theorem least (P:4≤r) (Q:Mist.floorQ r≤q) (hp:p.Prime) (large:12*q+4≤p)
    (test:Halo.blocked q (rate q) (p+1) (2^(widthBits q p-1)) (q^prefixBits q p)):
    IsLeast {M | SetPeriod (2*q*p) M} (answer q p) ∧
    ∀M, SetPeriod (2*q*p) M → answer q p∣M:=by
  have G:=budget P Q
  exact Drift.least_clog G hp Fact.out G.old large test

end Torus.Duplex.Ridge.Gale
