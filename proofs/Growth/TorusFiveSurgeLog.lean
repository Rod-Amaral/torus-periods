import TorusFiveSurgeSharp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

open Filter Real
open scoped Topology

theorem logs {E:ℕ} (p:0<r) (q:0<t) (n:0<N) (e:0<E)
    (w:r^a*E^s≤t^a*N^s) :
    (a:ℝ)*log (r/(t:ℝ)) ≤ s*log (N/(E:ℝ)):=by
  have v: (r:ℝ)^a*(E:ℝ)^s≤(t:ℝ)^a*(N:ℝ)^s:=by exact_mod_cast w
  have z:=log_le_log (by positivity) v
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at z
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
  linarith only [z]

noncomputable def rateRatio (N r:ℕ) : ℝ:=
  log ((N:ℝ)/(rareSet N r).card) / ((r:ℝ)*log ((r:ℝ)/heightIndex N))

theorem error (s2:2≤s) (low:0<heightIndex N) (hi:heightIndex N<r)
    (n:0<N) (pin:Pinched N r s (heightIndex N)) :
    |rateRatio N r-1| ≤ 3/(s:ℝ):=by
  let t:=heightIndex N
  let E:=(rareSet N r).card
  change 0<t at low
  change t<r at hi
  have p:0<r:=by omega
  have q:0<s:=by omega
  have e:0<E:=by
    by_contra! h
    have w:t^((s+3)*r)*N^s≤r^((s+3)*r)*E^s:=pin.2
    rw [show E=0 by omega,zero_pow q.ne',mul_zero] at w
    exact (by positivity:0<t^((s+3)*r)*N^s).not_ge w
  have a:=logs p low n e pin.1
  have b:=logs low p e n pin.2
  have hu : 0<log ((r:ℝ)/t):=log_pos ((one_lt_div (by positivity)).mpr (by exact_mod_cast hi))
  have sw : log ((t:ℝ)/r) = -log ((r:ℝ)/t):=by rw [←log_inv,inv_div]
  have se : log ((E:ℝ)/N) = -log ((N:ℝ)/E):=by rw [←log_inv,inv_div]
  change (((s-1)*r:ℕ):ℝ)*log ((r:ℝ)/t)≤s*log ((N:ℝ)/E) at a
  change (((s+3)*r:ℕ):ℝ)*log ((t:ℝ)/r)≤s*log ((E:ℝ)/N) at b
  rw [Nat.cast_mul,Nat.cast_sub (by omega:1≤s),Nat.cast_one] at a
  rw [sw,se,Nat.cast_mul,Nat.cast_add] at b
  have z:0<(r:ℝ)*log ((r:ℝ)/t):=by positivity
  change |log ((N:ℝ)/E)/((r:ℝ)*log ((r:ℝ)/t))-1|≤3/(s:ℝ)
  rw [abs_le]
  constructor <;> field_simp <;> norm_num at * <;> linarith only [a,b,z]

end Torus.Distribution.Surge
