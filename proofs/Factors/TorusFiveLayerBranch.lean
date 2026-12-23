import TorusFiveLayerCost

/-! Extracting compatible partial graphs. -/
namespace Torus.PrimeBudget
open Finset
open scoped Classical
variable {p a k j h m n c D z : ℕ} {S T : Finset (Fin k)} {f : Fin k → Point}

theorem cascade (hp : p.Prime) (ha : 0<a) (cap : Cap (p^a) (p^(a+h)) f)
    (mixed : ∃ i j, ¬ (p:ℤ) ∣ (f j).2-(f i).2)
    (n : ℕ) (depth : j+n=a) (hD : 0<D) (hc : 0<c)
    (rx : funded p a j D f S) (limit : p^j*S.card < (c+1)*D) (enough : c*z<S.card)
    (x : share p (fun i => (f i).1) j S) (y : share p (fun i => (f i).2) j S) :
    ∃ u∈S, p^j*cost p n z ≤ ∑ v∈S.erase u, costAt p a h (f u) (f v) := by
  induction n generalizing S j D c z with
  | zero =>
    rw [add_zero] at depth
    subst j
    have le := unique_leaf hp ha cap mixed x y
    obtain ⟨u,hu⟩ := card_pos.mp (Nat.zero_lt_of_lt enough)
    have sm := Nat.le_mul_of_pos_left z hc
    exact ⟨u,hu,by rw [cost,show z=0 by omega,mul_zero];exact Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨A,b,asub,hb,big,lim,kept,ay⟩ := portion hp (by omega) hD rx limit enough x y
    obtain ⟨T,ta,tm,tx,split⟩ := choose (g:=fun i => (f i).1) (j:=j) hp.pos
      (Nat.zero_lt_of_lt big) (fun i hi v hv => x i (asub hi) v (asub hv))
    obtain ⟨E,hE,kept2,lb⟩ := adjust hD ta tm kept lim
    obtain ⟨w,good,price⟩ := distribute hp.pos hb n big (card_le_card ta) tm
    obtain ⟨u,hu,pay⟩ := ih (by omega) hE hb kept2 lb good tx (fun i hi v hv => ay i (ta hi) v (ta hv))
    refine ⟨u,asub (ta hu),?_⟩
    refine le_trans ?_ (sum_le_sum_of_subset (erase_subset_erase u asub))
    rw [split_sum ta hu]
    refine le_trans (Nat.mul_le_mul_left (p^j) price) ?_
    rw [mul_add,←mul_assoc (p^j) p,←pow_succ]
    refine Nat.add_le_add ?_ pay
    rw [←card_sdiff_of_subset ta,mul_comm,←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro v hv
    obtain ⟨va,vt⟩ := mem_sdiff.mp hv
    exact charge hp (by omega) ⟨x u (asub (ta hu)) v (asub va),split u hu v va vt,ay u (ta hu) v va⟩

#print axioms cascade
end Torus.PrimeBudget
