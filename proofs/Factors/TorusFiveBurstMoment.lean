import TorusFiveCoreInterval
import TorusFiveTailMoment
namespace Torus.Distribution
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a b x y : ℕ} {S T:Finset ℕ}

def hitsK (S:Finset ℕ) (k N:ℕ) := ∑ m∈upto N,(score S m).descFactorial k

theorem hitsK_rec (pr:∀p∈S,p.Prime) (k N:ℕ) :
    hitsK S (k+1) N=∑ p∈S,hitsK (S.erase p) k (N/p) := by
  unfold hitsK
  simp_rw [remove_divisor]
  rw [sum_comm]
  exact sum_congr rfl fun p h => divisor_sum (pr p h) N k pr

theorem hitsK_scale (pr:∀p∈S,p.Prime) (k N d:ℕ) :
    d*hitsK S k (N/d)≤hitsK S k N := by
  induction k generalizing S N with
  | zero => simpa [hitsK,size_upto] using Nat.mul_div_le N d
  | succ k ih =>
    rw [hitsK_rec pr,hitsK_rec pr,mul_sum]
    apply sum_le_sum
    intro p hp
    rw [Nat.div_div_eq_div_mul,mul_comm d p,←Nat.div_div_eq_div_mul]
    exact ih (fun q h=>pr q (mem_of_mem_erase h)) _

theorem hitsK_upper (pd:1<D) (good:∀p∈S,p.Prime ∧ D<p ∧ p≤D^32) (k N:ℕ) :
    hitsK S k N≤64^k*N := by
  induction k generalizing S N with
  | zero=>simp [hitsK,size_upto]
  | succ k ih =>
    rw [hitsK_rec (fun p h=>(good p h).1)]
    apply le_trans (b:=∑ p∈S,64^k*(N/p))
    · exact sum_le_sum fun p _=>ih (fun q h=>good q (mem_of_mem_erase h)) _
    rw [←mul_sum,pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (one_range pd good _)

theorem hitsK_weighted (hp:p.Prime) (N k t:ℕ) (pr:∀q∈S,q.Prime)
    (other:∀q∈T,q.Prime) (abs:p∉T) :
    (∑ x∈upto N,(if p∣x then (score (S.erase p) x).descFactorial k else 0)*
      (score T x).descFactorial t) =
    ∑ i∈upto (N/p),(score (S.erase p) i).descFactorial k*(score T i).descFactorial t := by
  simp_rw [ite_mul,zero_mul]
  rw [←sum_filter]
  symm
  have v (i:ℕ) : score T (i*p)=score T i := by
    simpa only [erase_eq_of_notMem abs] using drop_prime hp i other
  refine sum_bij (fun i _ => i*p) ?_ ?_ ?_ (fun i _ => by rw [drop_prime hp i pr,v])
  · intro i hi
    obtain ⟨pos,le⟩ := mem_upto.mp hi
    exact mem_filter.mpr ⟨mem_upto.mpr ⟨Nat.mul_pos pos hp.pos,
      (Nat.le_div_iff_mul_le hp.pos).mp le⟩,dvd_mul_left _ _⟩
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp.pos e
  intro x h
  obtain ⟨v,dv⟩ := mem_filter.mp h
  obtain ⟨pos,le⟩ := mem_upto.mp v
  exact ⟨x/p,mem_upto.mpr ⟨Nat.div_pos (Nat.le_of_dvd pos dv) hp.pos,
    Nat.div_le_div_right le⟩,Nat.div_mul_cancel dv⟩

#print axioms hitsK_scale
#print axioms hitsK_upper
end Torus.Distribution
