import TorusFiveArborOrbitRayEmberRoom
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
open Digits Ovals Mix Torus.High Ridge Ridge.Palette
variable {q p a b h n:ℕ}
local notation "F" => ZMod q

def rate (q:ℕ):ℕ:=Nat.log 2 q / 20

def bonus (q:ℕ):ℕ:=2*(rate q-1)

theorem rate_min (A:2^(20*n)≤q):n≤rate q:=by
  unfold rate
  rw [Nat.le_div_iff_mul_le (by decide:0<20),mul_comm]
  exact Nat.le_log_of_pow_le (by decide) A

theorem rate_floor (Q:0<q):2^(20*rate q)≤q:=by
  have E:20*rate q≤Nat.log 2 q:=Nat.mul_div_le _ _
  exact le_trans (Nat.pow_le_pow_right (by decide) E) (Nat.pow_log_le_self 2 Q.ne')

theorem least (Q:2^100≤q) (F₀:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+bonus q*((q^b-(p+1))/(q-1)))):
    IsLeast {r|SetPeriod (2*q*p) r} (p^2*(2^(a+1)*q^(b+2))) ∧
    ∀r,SetPeriod (2*q*p) r → p^2*(2^(a+1)*q^(b+2))∣r:=by
  let _ : Fact q.Prime:=⟨F₀.qprime⟩
  have E:5≤rate q:=rate_min Q
  obtain ⟨S,V,M⟩:=scheme E (rate_floor F₀.qprime.pos)
  exact Pack.least S V M F₀ I

theorem many (H:q.Prime) (Q:2^100≤q) (N:ℕ):
    ∃a b:ℕ,∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,N<p ∧ SeamData q p a b ∧
        2^(a+1)+(q-1)*(q^b-(p+1))+(bonus q-2)*((q^b-(p+1))/(q-1))+N<q*(p+1) ∧
        q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+bonus q*((q^b-(p+1))/(q-1))) ∧
        exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  let _ : Fact q.Prime:=⟨H⟩
  have E:5≤rate q:=rate_min Q
  obtain ⟨S,V,M⟩:=scheme E (rate_floor H.pos)
  have D:bonus q-2=2*(rate q-2):=by unfold bonus;omega
  have W:bonus q=2*(rate q-2)+2:=by unfold bonus;omega
  rw [D,W]
  exact Pack.many (k:=rate q-2) S (by omega) M (by omega) N

end
end Torus.Duplex.Dusk
