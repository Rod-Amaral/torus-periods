import TorusFivePrimeReserve
import TorusFivePrimeBill

namespace Torus.PrimeBudget
open Finset
variable {p a k j z h : ℕ} {S : Finset (Fin k)} {f : Fin k → Point}

theorem branch (hp : p.Prime) (n : ℕ) (depth : j+n=a) (sp : 0<S.card)
    (rx : reserve p a j z f S)
    (x : share p (fun i => (f i).1) j S) (y : share p (fun i => (f i).2) j S) :
    ∃ u∈S, p^j*(S.card+cost p n z) ≤
      (∑ i ∈ S.erase u, both p a h (f u) (f i)) + p^j*(z+1) := by
  induction n generalizing S j z with
  | zero =>
    rw [add_zero] at depth
    subst j
    obtain ⟨u,hu⟩ := card_pos.mp sp
    refine ⟨u,hu,?_⟩
    have low := leaf (h:=h) hu x y
    have eq : S.card+cost p 0 z = S.card-1+(z+1) := by rw [cost];omega
    rw [eq,mul_add]
    exact Nat.add_le_add_right low _
  | succ n ih =>
    obtain ⟨T,ts,size,keep,tx,ty,paid⟩ := descend (h:=h) hp (by omega) sp rx x y
    obtain ⟨u,hu,ub⟩ := ih (S:=T) (j:=j+1) (z:=z/p) (by omega) (Nat.zero_lt_of_lt size) keep tx ty
    refine ⟨u,ts hu,?_⟩
    rw [split_sum ts hu]
    refine bill hp.pos j n S.card T.card _ _ size (card_le_card ts) ?_ ub
    rw [←card_sdiff_of_subset ts,mul_comm,←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro v hv
    exact paid u hu v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2

theorem bound (hp : p.Prime) (ha : 0<a) (c : HasCap (p^a) (p^(a+h)) k) (big : p^a<k) :
    cost p a (k-p^a-1) ≤ h*(p^a-p^(a-1))+p^(a-1) := by
  obtain ⟨f,cap⟩ := c
  have rx : reserve p a 0 (k-p^a-1) f univ := by
    intro u hu
    have l := capacity cap _ (notMem_erase u univ)
    simp only [pow_zero,one_mul,card_univ,Fintype.card_fin]
    omega
  obtain ⟨u,hu,b⟩ := branch (h:=h) hp a (zero_add a)
    (show 0<(univ : Finset (Fin k)).card by simp; omega) rx
    (by intro i _ j _;simp) (by intro i _ j _;simp)
  simp only [pow_zero,one_mul,card_univ,Fintype.card_fin,both,sum_add_distrib] at b
  have l := capacity cap _ (notMem_erase u univ)
  have s := limit hp ha cap _ (notMem_erase u univ)
  omega

#print axioms bound
end Torus.PrimeBudget
