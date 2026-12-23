import TorusFiveBurstBands
namespace Torus.Distribution
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a b x y : ℕ} {S T:Finset ℕ}




variable {G:Finset (Finset ℕ)}


theorem Bands.pair (pd:64≤D) (h:Bands D Y G) (s:S∈G) (t:T∈G) (N:ℕ) :
    N*(∑m∈upto N,(score S m).descFactorial 7*(score T m).descFactorial 7)
    ≤ (hitsK S 7 N+Y^7)*hitsK T 7 N+(if S=T then N*(toll*N) else 0) := by
  obtain ⟨d,v,e,w⟩:=h.good S s
  by_cases f:S=T
  · subst T
    rw [ite_eq_left rfl]
    simp_rw [←sq]
    exact (Nat.mul_le_mul_left N (w.square (pd.trans v) N)).trans (Nat.le_add_left _ _)
  rw [ite_eq_right f,add_zero]
  obtain ⟨_,_,_,u⟩:=h.good T t
  have sub:S⊆upto Y:=fun p j=>mem_upto.mpr ⟨(w.1 p j).1.pos,(w.1 p j).2.2.trans e⟩
  have sz:=card_le_card sub
  rw [size_upto] at sz
  exact (pair_count (fun p j=>(w.1 p j).1) (fun p j=>(u.1 p j).1)
    (h.dis _ s _ t f) _ _ _).trans (Nat.mul_le_mul_right _
      (Nat.add_le_add_left (Nat.pow_le_pow_left sz _) _))

theorem Bands.second (pd:64≤D) (h:Bands D Y G) (N:ℕ) :
    N*(∑m∈upto N, bundle G m^2)
      ≤ (sumK G N+G.card*Y^7)*sumK G N+G.card*(N*(toll*N)) := by
  have v (m:ℕ) : bundle G m^2=∑S∈G,∑T∈G,
      (score S m).descFactorial 7*(score T m).descFactorial 7 := by
    rw [sq,bundle,sum_mul]
    exact sum_congr rfl fun _ _=>mul_sum _ _ _
  simp_rw [v]
  rw [sum_comm,mul_sum]
  have z (S) (hs:S∈G) :
      N*(∑m∈upto N,∑T∈G,(score S m).descFactorial 7*(score T m).descFactorial 7) ≤
      (hitsK S 7 N+Y^7)*sumK G N+N*(toll*N) := by
    rw [sum_comm,mul_sum]
    have w:=sum_le_sum (s:=G) (fun T ht=>h.pair pd hs ht N)
    rw [sum_add_distrib,←mul_sum (a:=hitsK S 7 N+Y^7),sum_ite_eq,ite_eq_left hs] at w
    exact w
  have w:= sum_le_sum z
  rw [sum_add_distrib,←sum_mul,sum_add_distrib,sum_const,smul_eq_mul,sum_const,smul_eq_mul] at w
  exact w

def allowance := 64^7+toll

theorem Bands.variance (pd:64≤D) (h:Bands D Y G) (big:G.card*Y^7≤N) :
    N*(∑m∈upto N,bundle G m^2) ≤ (sumK G N)^2 + allowance * G.card * N^2 := by
  apply (h.second pd N).trans
  have g:=Nat.mul_le_mul big (h.high pd N)
  unfold allowance
  nlinarith only [g]

#print axioms Bands.variance
end Torus.Distribution
