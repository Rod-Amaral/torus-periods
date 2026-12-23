import TorusFiveArborOrbitRayThreePrimes
import TorusFiveArborOrbitRaySmallPrime
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

theorem large_witness (Q:q.Prime) (big:17≤q) (N:ℕ):
    ∃p a b:ℕ,N<p ∧ Witness q p a b:=by
  obtain ⟨L,H⟩:=short_prime (2048*q*q) (by have :=Q.pos;positivity)
  let m:=N+L+1
  obtain ⟨b,a,B,V⟩:∃b a:ℕ,m≤b ∧ Away q b a:=by
    rcases away_pair Q (by omega) m with ⟨a,E⟩|⟨a,E⟩
    · exact ⟨m,a,le_rfl,E⟩
    exact ⟨m+1,a,by omega,E⟩
  have E:b<q^b:=Nat.lt_pow_self Q.one_lt
  unfold m at B
  obtain ⟨p,P,Y,D⟩:=H (q^b) (by omega)
  exact ⟨p,a,b,by omega,power_witness Q big P V (by omega) Y D⟩

theorem unbounded_peak_gap (k:ℕ):
    ∃q:ℕ,q.Prime ∧ 17≤q ∧ ∀N:ℕ,∃p:ℕ,p.Prime ∧ q<p ∧ N<p ∧
    Squarefree (2*q*p) ∧ (2*q*p).primeFactors.card=3 ∧
    ∃T M:ℕ,IsLeast {r:ℕ|0<r ∧ CrestPeriod q p r} T ∧
      IsLeast {r:ℕ|SetPeriod (2*q*p) r} M ∧ k*(p^2*T)<M:=by
  obtain ⟨q,R,Q⟩:=Nat.exists_infinite_primes (17+2*k)
  have J:17≤q:=by omega
  refine ⟨q,Q,J,fun N=>?_⟩
  obtain ⟨p,a,b,H,W⟩:=large_witness Q J N
  exact ⟨p,W.prime,W.large,H,large_gap Q J W (by omega)⟩

end Torus.Duplex.Ridge.Palette
