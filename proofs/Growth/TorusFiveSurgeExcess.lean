import TorusFiveSurgeLimit
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

open Filter Real
open scoped Topology

variable {M R:ℕ→ℕ}

noncomputable def excess (N r d:ℕ) :=
  (rareSet N r).filter (fun m=>(d+1)*r<d*m.primeFactors.card)

theorem moment (le:N≤scaleTop t) (k:ℕ) (U:Finset ℕ) (inc:U⊆upto N) (freq:∀m∈U,k≤m.primeFactors.card) :
    k.factorial*U.card≤rate t^k*N := by
  let S:=primesUp N
  have large (m:ℕ) (h:m∈U) : k≤score S m := by
    have mem:=inc h
    have sub : m.primeFactors⊆S.filter (fun p => p∣m) := by
      intro q hq
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hq
      exact mem_filter.mpr ⟨up_iff.mpr ⟨pr,(Nat.le_of_dvd (by omega) d).trans (mem_upto.mp mem).2⟩,d⟩
    exact (freq m h).trans (card_le_card sub)
  have lim : ∀ p∈S,p.Prime ∧ p≤scaleTop t :=
    fun _ h => ⟨(up_iff.mp h).1,(up_iff.mp h).2.trans le⟩
  apply le_trans _ (moments lim N k)
  apply le_trans _ (sum_le_sum_of_subset (show U⊆upto N from inc))
  rw [mul_comm,←smul_eq_mul,←sum_const,←Nat.descFactorial_self]
  exact sum_le_sum fun m h => Nat.descFactorial_le _ (large m h)

theorem many_prime_factors (pos:0<t) (le:N≤scaleTop (t+1)) (r:ℕ) (U:Finset ℕ) (inc:U⊆upto N) (freq:∀m∈U,r≤m.primeFactors.card) :
    r^r*U.card≤(1024*t)^r*N:=by
  have s:4*rate (t+1)≤1024*t:=by unfold rate;omega
  calc
    _ ≤ (4^r*r.factorial)*U.card:=Nat.mul_le_mul_right _ (power_fact _)
    _ = 4^r*(r.factorial*U.card):=mul_assoc _ _ _
    _ ≤ 4^r*(rate (t+1)^r*N):=Nat.mul_le_mul_left _ (moment le r U inc freq)
    _ ≤ _:=by rw [←mul_assoc,←mul_pow];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left s r)

theorem excess_bound (d0:0<d) (sdef:s=5*d+1) (p:0<t)
    (room:1024^s*t≤r) (_pr:0<r) (le:N≤scaleTop (t+1)) :
    r^((s+4)*r)*(excess N r d).card^s≤t^((s+4)*r)*N^s:=by
  have dv:0≤r/d:=Nat.zero_le _
  let k:=r+r/d+1
  have large (m:ℕ) (h:m∈excess N r d):k≤m.primeFactors.card:=by
    have e:=(mem_filter.mp h).2
    rw [add_mul,one_mul] at e
    have gt : r/d < m.primeFactors.card-r:=by
      rw [Nat.div_lt_iff_lt_mul d0,Nat.sub_mul,mul_comm _ d,mul_comm r d]
      omega
    unfold k
    omega
  have up : excess N r d⊆upto N:=
    (filter_subset _ _).trans (filter_subset _ _)
  have kbig : r≤k:=by unfold k;omega
  have h:=end_upper (by omega:0<s) (room.trans kbig) (many_prime_factors p le k _ up large)
    (by omega:0<k)
  have m:(s+4)*r≤(s-1)*k:=by
    have e:=Nat.lt_div_mul_add (a:=r) d0
    rw [sdef,Nat.add_sub_cancel]
    unfold k
    nlinarith only [e]
  have z:=Nat.mul_le_mul_right ((excess N r d).card^s) (Nat.pow_le_pow_left kbig ((s-1)*k))
  obtain ⟨j,f⟩:=Nat.exists_eq_add_of_le m
  have tr:t≤r:=(Nat.le_mul_of_pos_left _ (by positivity:0<1024^s)).trans room
  have l:=z.trans h
  rw [f,pow_add,pow_add,mul_right_comm (r^_),mul_right_comm (t^_)] at l
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tr j)).trans l)
    (Nat.pow_pos p)

end Torus.Distribution.Surge
