import TorusFiveFirstFact
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem sm_product (N p:ℕ) : (∏ x∈upto N,smoothPart x p)=smoothPart N.factorial p := by
  unfold smoothPart
  rw [prod_comm]
  apply prod_congr rfl
  intro q _
  rw [←show (∏ x∈upto N,x)=N.factorial from prod_Ico_id_eq_factorial _, Nat.factorization_prod_apply
    (fun x hx => (mem_upto.mp hx).1.ne'),prod_pow_eq_pow_sum]

theorem sm_multiples (hp:p.Prime) (N:ℕ) :
    (∏ x∈upto N, if p∣x then smoothPart x p else 1) ≤ (p^(N/p))^4 := by
  have ep : smoothPart p p=p := sm_all hp.pos (by simp [hp.primeFactors])
  have eq : (∏ x∈upto (N/p), smoothPart (x*p) p) =
      (∏ x∈(upto N).filter (p∣·), smoothPart x p) := by
    refine prod_bij (fun i _ => i*p) ?_ ?_ ?_ (fun _ _ => rfl)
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
  rw [←prod_filter,←eq]
  calc
    _ = ∏ x∈upto (N/p), smoothPart x p*p :=
      prod_congr rfl fun _ h => by rw [sm_mul (mem_upto.mp h).1 hp.pos,ep]
    _ = smoothPart (N/p).factorial p*p^(N/p) := by
      rw [prod_mul_distrib,sm_product,prod_const,size_upto]
    _ ≤ p^(3*(N/p))*p^(N/p) := Nat.mul_le_mul_right _ (sm_fact hp.pos _)
    _ = _ := by rw [←pow_add,←pow_mul];congr 1;ring

theorem charge_bound (N:ℕ) : (∏ x∈upto N, charge x) ≤ N.factorial^4 := by
  have each (x:ℕ) (h:x∈upto N) :
      charge x=∏ p∈primesUp N, if p∣x then smoothPart x p else 1 := by
    have eq : (primesUp N).filter (·∣x)=x.primeFactors := by
      ext p
      rw [mem_filter,up_iff,Nat.mem_primeFactors]
      obtain ⟨pos,lt⟩ := mem_upto.mp h
      exact ⟨fun g => ⟨g.1.1,g.2,pos.ne'⟩,fun g => ⟨⟨g.1,(Nat.le_of_dvd pos g.2.1).trans lt⟩,g.2.1⟩⟩
    rw [←prod_filter,eq]
    rfl
  rw [prod_congr rfl each,prod_comm]
  apply le_trans (b:=∏ p∈primesUp N, (p^(N/p))^4)
  · exact prod_le_prod fun _ h => sm_multiples (up_iff.mp h).1 N
  rw [prod_pow]
  exact Nat.pow_le_pow_left (factorial_bill _) _

theorem average_price (N:ℕ) : (∏ x∈upto N, price x) ≤ N.factorial^6 := by
  unfold price
  rw [prod_mul_distrib,prod_pow,show (∏ x∈upto N,x)=N.factorial from prod_Ico_id_eq_factorial _,
    show 6=2+4 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (charge_bound _)

#print axioms average_price
end Torus.Distribution
