import TorusFiveStackUnified
namespace Torus.Stack
open Distribution


set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem check_small_divisors (m n:ℕ) (large : 2≤m) (sq : m<n*n)
    (test : (List.range n).all (fun d => decide (d<2 ∨ m%d≠0))=true) : m.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨large,?_⟩
  intro d hd hm dvd
  have t := List.all_eq_true.mp test d (List.mem_range.mpr (hm.trans_lt (Nat.sqrt_lt.mpr sq)))
  exact (of_decide_eq_true t).resolve_left (by omega) (Nat.mod_eq_zero_of_dvd dvd)



theorem order43 : Ordered [43] := by
  rw [Ordered]
  exact ⟨by decide,by decide,by simp,trivial⟩

theorem order89 : Ordered [89,43] := by
  rw [Ordered]
  exact ⟨by decide,by decide,by simp,order43⟩

theorem order179 : Ordered [179,89,43] := by
  rw [Ordered]
  exact ⟨by decide,by decide,by simp,order89⟩

theorem success_pair (p q:ℕ) (hp:p.Prime) (hq:q.Prime) (big:43≤q) (gap:2*q≤p) :
    tau (q*p) ((q*p)^2)=2*(q*p) := by
  have ord:Ordered [p,q] := by
    refine ⟨hp,by omega,?_,hq,big,?_,trivial⟩
    · simp;omega
    simp
  rw [mul_comm q p]
  simpa only [List.prod_cons,List.prod_nil,mul_one] using
    (square_test ord).mpr (by simp [Spaced];omega)

theorem triple :
    tau (43*89) ((43*89)^2)=2*(43*89) ∧
    tau (43*179) ((43*179)^2)=2*(43*179) ∧
    tau (89*179) ((89*179)^2)=2*(89*179) ∧
    tau 685033 (685033^2)<2*685033 ∧ (exactFormula 685033).factorization 179=3 := by
  refine ⟨success_pair _ _ (by decide) (by decide) (by decide) (by decide),
    success_pair _ _ (by decide) (by decide) (by decide) (by decide),
    success_pair _ _ (by decide) (by decide) (by decide) (by decide),?_,?_⟩
  · apply lt_of_le_of_ne (tau_bound _ _)
    change ¬ tau [179,89,43].prod ([179,89,43].prod^2)=2*[179,89,43].prod
    rw [square_test order179]
    simp [Spaced]
  exact (largest_prime order179 (by simp [Spaced])).trans (by decide)

theorem success : firstFull 29395187=864077018764969 := by
  have ord:Ordered [7681,89,43] := by
    rw [Ordered]
    exact ⟨check_small_divisors _ 88 (by decide) (by decide) (by decide),by decide,by simp,order89⟩
  exact (minimum (a:=0) ord (by decide)).mpr (by simp [Spaced])

theorem even :
    tau 61232 1874678912<122464 ∧ (exactFormula 61232).factorization 89=3 ∧
    firstFull 950128=451371608192 := by
  refine ⟨lt_of_le_of_ne (tau_bound 61232 1874678912) ?_,?_,?_⟩
  · exact fun g=> (show ¬Spaced (2^4) [89,43] by simp [Spaced]) ((full_at 4 order89).mp g)
  · exact (last_power (a:=4) order89 (by simp [Spaced]) (Or.inl (by simp))).trans (by decide)
  have ord:Ordered [1381,43] := by
    rw [Ordered]
    exact ⟨check_small_divisors _ 38 (by decide) (by decide) (by decide),by decide,by simp,order43⟩
  exact (minimum (a:=4) ord (by decide)).mpr (by simp [Spaced])

#print axioms triple
#print axioms success
#print axioms even
end Torus.Stack
