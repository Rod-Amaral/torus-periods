import TorusFiveBurstVariance
namespace Torus.Distribution
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a b x y : ℕ} {S T:Finset ℕ}




variable {G:Finset (Finset ℕ)}



noncomputable def nearSquare (D N:ℕ) := (upto N).filter
    (fun m=> 1<m ∧ 2*firstFull m≤m^2*D)

theorem Bands.vanish (pd:64≤D) (h:Bands D Y G) (small:m∈nearSquare D N) :
    bundle G m=0 := by
  obtain ⟨_,hm,le⟩:=mem_filter.mp small
  have H:=first_least hm
  have v:tau m (firstFull m)=2*m := le_antisymm (tau_bound _ _) ((tau_isGreatest hm H.1.1).2 H.1.2)
  apply sum_eq_zero
  intro S hs
  obtain ⟨d,w,_,g⟩:=h.good S hs
  exact g.zero (pd.trans w) hm H.1.1 v (le.trans (Nat.mul_le_mul_left _ w))

theorem Bands.deviation (pd:64≤D) (h:Bands D Y G) (N:ℕ) (u:m∈upto N) :
    (if 1<m ∧ 2*firstFull m≤m^2*D then (sumK G N)^2 else 0)+
      2*sumK G N*N*bundle G m ≤ N^2*bundle G m^2+(sumK G N)^2 := by
  split
  next v=>rw [h.vanish pd (show m∈nearSquare D N from mem_filter.mpr ⟨u,v⟩)];simp
  next =>
    have w : 2*(N*bundle G m)*sumK G N ≤ (N*bundle G m)^2+(sumK G N)^2 := by
      exact_mod_cast (show 2*((N:ℤ)*bundle G m)*sumK G N ≤ ((N:ℤ)*bundle G m)^2+
        (sumK G N:ℤ)^2 by nlinarith [sq_nonneg ((N:ℤ)*bundle G m-sumK G N)])
    nlinarith only [w]

theorem Bands.empty (pd:64≤D) (h:Bands D Y G) (big:G.card*Y^7≤N) :
    (nearSquare D N).card*(sumK G N)^2 ≤ allowance * G.card * N^3 := by
  have u:=sum_le_sum (s:=upto N) (fun m e=>h.deviation pd N e)
  rw [sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,←mul_sum,sum_bundle,
    sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,size_upto] at u
  have w:=Nat.mul_le_mul_left N (h.variance pd big)
  unfold nearSquare
  nlinarith only [u,w]

def fee:=allowance*(8^7)^2

theorem Bands.loss (pd:64≤D) (h:Bands D Y G) (big:G.card*Y^7≤N)
    (pn:0<N) (g:0<G.card) : G.card*(nearSquare D N).card≤fee*N := by
  have sz:=h.low pd ((Nat.le_mul_of_pos_left _ g).trans big)
  have w:=Nat.mul_le_mul_left (nearSquare D N).card (Nat.pow_le_pow_left sz 2)
  have z:=Nat.mul_le_mul_left ((8^7)^2) (h.empty pd big)
  apply Nat.le_of_mul_le_mul_left _ (show 0<G.card*N^2 by positivity)
  unfold fee
  nlinarith only [w,z]

#print axioms Bands.loss
end Torus.Distribution
