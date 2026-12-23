import TorusFiveSurgeExcess
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

open Filter Real
open scoped Topology

variable {M R:ℕ→ℕ}

theorem compare {B E:ℕ} (p:0<t) (tr:2*t≤r)
    (low:t^((s+3)*r)*N^s≤r^((s+3)*r)*E^s)
    (high:r^((s+4)*r)*B^s≤t^((s+4)*r)*N^s) :
    2^r*B^s ≤ E^s:=by
  let a:=(s+3)*r
  have v:(s+4)*r=a+r:=by unfold a;ring
  have r0:0<r:=by omega
  rw [v,pow_add,pow_add,mul_assoc,mul_right_comm (t^_)] at high
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos p (n:=r))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos r0 (n:=a))
  calc
    _ = r^a*((2*t)^r*B^s):=by rw [mul_pow];ring
    _ ≤ r^a*(r^r*B^s):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left tr _))
    _ ≤ _:=high
    _ ≤ r^a*E^s*t^r:=Nat.mul_le_mul_right _ low
    _ = _:=by ring

theorem concentrate (hm:Tendsto M atTop atTop)
    (gain:Tendsto (fun i=>(R i:ℝ)/log (log (M i:ℝ))) atTop atTop)
    (size:Tendsto (fun i=>(R i:ℝ)*log (R i:ℝ)/log (M i:ℝ)) atTop (𝓝 0)) (d0:0<d) :
    ∀ᶠ i in atTop,0<(rareSet (M i) (R i)).card ∧
      2^(R i)*(excess (M i) (R i) d).card^(5*d+1) ≤
        (rareSet (M i) (R i)).card^(5*d+1):=by
  let s:=5*d+1
  have s2:2≤s:=by unfold s;omega
  filter_upwards [hm.eventually (eventually_gt_atTop 1),
    (large_index hm).eventually (eventually_ge_atTop (64*(s+3)^2)),
    (large_index hm).eventually (eventually_gt_atTop 0),
    gain_of hm gain 2,gain_of hm gain (2^(30*s)),gain_of hm gain (1024^s),
    size_of hm gain size (256*s)] with i n t u g a x b
  have pin:=rate_law s2 t a b n
  have l:=pin.2
  have upper:=excess_bound d0 (rfl:s=5*d+1) u x (by omega) (index_bounds n).2.le
  refine ⟨?_,compare u g l upper⟩
  by_contra! h
  have q:0<M i:=by omega
  rw [show (rareSet (M i) (R i)).card=0 by omega,zero_pow (by omega:s≠0),mul_zero] at l
  exact (by positivity:0<(heightIndex (M i))^((s+3)*R i)*(M i)^s).not_ge l

#print axioms concentrate

end Torus.Distribution.Surge
