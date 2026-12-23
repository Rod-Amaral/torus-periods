import TorusFiveHeavy

/-! Follow a heavy branch through *both* coordinate digits. -/
namespace Torus.PrimeBudget
open Finset
variable {p a k j h m : ℕ} {S T : Finset (Fin k)} {f : Fin k → Point}

theorem weight (hp : p.Prime) (n : ℕ) (depth : j+n=a) (sp : m<S.card)
    (x : share p (fun i => (f i).1) j S) (y : share p (fun i => (f i).2) j S) :
    ∃ u∈S, p^j*(S.card-1+extra p n m) ≤
      ∑ i ∈ S.erase u, both p a h (f u) (f i) := by
  induction n generalizing S j m with
  | zero =>
    rw [add_zero] at depth
    subst j
    obtain ⟨u,hu⟩ := card_pos.mp (show 0<S.card by omega)
    exact ⟨u,hu,by simpa [extra] using leaf (h:=h) hu x y⟩
  | succ n ih =>
    obtain ⟨T,ts,size,tx,ty,paid⟩ := heavy (h:=h) (j:=j) (a:=a) hp (by omega) sp x y
    obtain ⟨u,hu,ub⟩ := ih (S:=T) (j:=j+1) (m:=m/p^2) (by omega) size tx ty
    refine ⟨u,ts hu,?_⟩
    rw [split_sum ts hu]
    have low : p^j*(S.card-T.card) ≤ ∑ v ∈ S \ T, both p a h (f u) (f v) := by
      rw [←card_sdiff_of_subset ts,mul_comm,←smul_eq_mul,←sum_const]
      apply sum_le_sum
      intro v hv
      exact paid u hu v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
    refine le_trans ?_ (Nat.add_le_add low ub)
    rw [pow_succ,mul_assoc,←mul_add]
    apply Nat.mul_le_mul_left
    have le := card_le_card ts
    have inc := Nat.mul_le_mul_left (p-1) (show m/p^2 ≤ T.card-1 by omega)
    have eq : p*(T.card-1)=(p-1)*(T.card-1)+(T.card-1) := by
      exact calc
        _ = (p-1+1)*(T.card-1) := by rw [Nat.sub_add_cancel hp.pos]
        _ = _ := by rw [add_mul,one_mul]
    rw [extra,mul_add,eq]
    omega

theorem toll (hp : p.Prime) (ha : 0<a) (c : HasCap (p^a) (p^(a+h)) k) (small : m<k) :
    k-1+extra p a m ≤ p^a+h*(p^a-p^(a-1))+p^(a-1) := by
  obtain ⟨f,cap⟩ := c
  obtain ⟨u,hu,b⟩ := weight (f:=f) (h:=h) (m:=m) hp a (zero_add a)
    (show m<(univ : Finset (Fin k)).card by simpa using small)
    (by intro i _ j _;simp) (by intro i _ j _;simp)
  simp only [pow_zero,one_mul,card_univ,Fintype.card_fin,both,sum_add_distrib] at b
  have l := capacity cap _ (notMem_erase u univ)
  have s := limit hp ha cap _ (notMem_erase u univ)
  omega

#print axioms toll
end Torus.PrimeBudget
