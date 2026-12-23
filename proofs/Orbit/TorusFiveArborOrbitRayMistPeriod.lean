import TorusFiveArborOrbitRayMistGeom
namespace Torus.Duplex.Ridge.Mist
open Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l R h s K M N:ℕ} [Fact q.Prime]
set_option exponentiation.threshold 650000


theorem secants (D:16≤d) (Q:d^600000≤q):
    Halo.Incidence q (q/d+1) (q/d):=by
  intro X Y U V H A B C L
  have P:q≤d*U.card:=by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul (by omega:0<d)).mp H).le
  have T:=thin_graph D Q P A B C L
  rw [Nat.le_div_iff_mul_le (by omega:0<d),mul_comm]
  exact T.le

theorem gains (D:16≤d) (Q:d^600000≤q) (W:3*q≤2^s):
    Flare.Gains q (q/d+1) (q/d) s:=by
  have P:0<d:=by omega
  have V:d^2≤q:=(Nat.pow_le_pow_right P (by decide:2≤600000)).trans Q
  have B:d≤q:=by nlinarith
  exact ⟨by nlinarith,by have :=Nat.div_pos B P;omega,W,secants D Q⟩

theorem budget (D:16≤d) (Q:d^600000≤q) (W:3*q≤2^s)
    (J:R+2*((s+4)*(q/d)+2)<q):Flare.Budget q R:=by
  apply (gains D Q W).budget
  unfold Flare.loss
  nlinarith only [J]

theorem least (D:16≤d) (Q:d^600000≤q) (W:3*q≤2^s)
    (J:R+2*((s+4)*(q/d)+2)<q) (hp:p.Prime) (large:12*q+4≤p)
    (test:Halo.blocked q R (p+1) (2^(widthBits q p-1)) (q^prefixBits q p)):
    IsLeast {M | SetPeriod (2*q*p) M} (answer q p) ∧
    ∀M, SetPeriod (2*q*p) M → answer q p∣M:=by
  have G:=budget D Q W J
  exact Flare.least_clog G hp Fact.out G.big large test

theorem many (D:16≤d) (Q:d^600000≤q) (W:3*q≤2^s)
    (J:R+2+2*((s+4)*(q/d)+2)<q) (N:ℕ):
    ∃a b:ℕ,∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,N<p ∧ SeamData q p a b ∧
        Halo.blocked q (R+2) (p+1) (2^(a+1)+N) (q^b) ∧
        (q-1)*(q*(p+1)+N)+R*(q^b-(p+1))<(q-1)*(2^(a+1)+(q+1)*(q^b-(p+1))) ∧
        exactFormula (2*q*p)=p^2*(2^(a+2)*q^(b+2)):=by
  exact Flare.many (budget D Q W J) (by omega) N

end Torus.Duplex.Ridge.Mist
