import TorusFiveRecordUpper
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
variable {k a u x b:ℕ}

theorem ordered_choices (n k:ℕ) : n.descFactorial (k+1)=n*(n-1).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ n (k+1),ih,Nat.descFactorial_succ (n-1),mul_left_comm]
    rw [Nat.sub_sub,Nat.add_comm 1]

theorem remove_divisor (S:Finset ℕ) (k m:ℕ) :
    (score S m).descFactorial (k+1)=
      ∑ p∈S,if p∣m then (score (S.erase p) m).descFactorial k else 0 := by
  rw [←sum_filter,ordered_choices]
  let T:=S.filter (fun p => p∣m)
  change T.card*(T.card-1).descFactorial k=∑ p∈T,(score (S.erase p) m).descFactorial k
  rw [←smul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro p h
  have eq : score (S.erase p) m=(T.erase p).card := by
    unfold score T
    congr 1
    ext x
    simp [and_assoc]
  rw [eq,card_erase_of_mem h]

theorem drop_prime (hp:p.Prime) (x:ℕ) (pr:∀ q∈S,q.Prime) :
    score (S.erase p) (x*p)=score (S.erase p) x := by
  unfold score
  congr 1
  ext q
  rw [mem_filter,mem_filter]
  constructor
  · rintro ⟨mem,d⟩
    obtain ⟨ne,g⟩ := mem_erase.mp mem
    exact ⟨mem,((pr _ g).dvd_mul.mp d).resolve_right (fun v =>
      ne ((Nat.prime_dvd_prime_iff_eq (pr _ g) hp).mp v))⟩
  exact fun h => ⟨h.1,dvd_mul_of_dvd_left h.2 _⟩

theorem divisor_sum (hp:p.Prime) (N k:ℕ) (pr:∀ q∈S,q.Prime) :
    (∑ x∈upto N,if p∣x then (score (S.erase p) x).descFactorial k else 0) =
      ∑ i∈upto (N/p),(score (S.erase p) i).descFactorial k := by
  rw [←sum_filter]
  symm
  refine sum_bij (fun i _ => i*p) ?_ ?_ ?_ (fun i _ => by rw [drop_prime hp i pr])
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

theorem moments (pr:∀ p∈S,p.Prime ∧ p≤scaleTop t) (N k:ℕ) :
    (∑ m∈upto N,(score S m).descFactorial k) ≤ rate t^k*N := by
  induction k generalizing S N with
  | zero => simp [size_upto]
  | succ k ih =>
    simp_rw [remove_divisor]
    rw [sum_comm]
    apply le_trans (b:=∑ p∈S,rate t^k*(N/p))
    · apply sum_le_sum
      intro p hp
      rw [divisor_sum (pr p hp).1 _ _ (fun _ h => (pr _ h).1)]
      exact ih (fun q h => pr q (mem_of_mem_erase h)) _
    rw [←mul_sum,pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (upper_mass _ _ pr)

#print axioms moments
end Torus.Distribution
