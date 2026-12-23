import TorusFiveBinaryHits

namespace Torus.BinaryThree.Test16

theorem read_next (w x i y : ℕ) (hy : y<32) :
    read (w ||| (y <<< (5*x))) i = read w i ||| (if i=x then y else 0) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [read,show 32=2^5 by decide,Nat.testBit_mod_two_pow,Nat.testBit_or,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  have zero {t : ℕ} (ht : 5 ≤ t) : y.testBit t=false :=
    Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by decide : 0<2) ht))
  by_cases a : k<5
  · rcases lt_trichotomy i x with h|h|h
    · simp [a,h.ne,show ¬5*i+k≥5*x by omega]
    · subst i;simp [a]
    · simp [a,h.ne',zero (show 5 ≤ 5*i+k-5*x by omega)]
  by_cases e : i=x
  · simp [a,e,zero (by omega : 5≤k)]
  simp [a,e]

def ordered (s : List ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => decide (x<16 ∧ x ∉ s ∧ parent x ∈ s) && ordered (x::s) xs

structure State (f : ℕ → ℕ) (s : List ℕ) (w p q : ℕ) : Prop where
  small : ∀ i ∈ s, i<16
  values : ∀ i, read w i=if i ∈ s then f i else 0
  once : ∀ k, p.testBit k=true → ∃ i ∈ s, Hit f i k
  twice : ∀ k, q.testBit k=true → ∃ i ∈ s, ∃ j ∈ s, i≠j ∧ Hit f i k ∧ Hit f j k

variable {f : ℕ → ℕ} {s : List ℕ} {w p q x : ℕ}
theorem State.put (h : State f s w p q) (size : f x<32) (hx : x<16) (fresh : x ∉ s) :
    State f (x::s) (w ||| (f x <<< (5*x))) (p ||| bits x (f x)) (q ||| (p &&& bits x (f x))) := by
  constructor
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact hx
    exact h.small _ e
  · intro i
    rw [read_next _ _ _ _ size,h.values]
    by_cases e : i=x
    · subst i;simp [fresh]
    simp [e]
  · intro k e
    rw [Nat.testBit_or,Bool.or_eq_true] at e
    rcases e with e|e
    · obtain ⟨i,hi,hit⟩ := h.once k e
      exact ⟨i,List.mem_cons_of_mem _ hi,hit⟩
    exact ⟨x,List.mem_cons_self,e⟩
  intro k e
  rw [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at e
  rcases e with e|⟨a,b⟩
  · obtain ⟨i,hi,j,hj,d,u,v⟩ := h.twice _ e
    exact ⟨i,List.mem_cons_of_mem _ hi,j,List.mem_cons_of_mem _ hj,d,u,v⟩
  obtain ⟨i,hi,u⟩ := h.once k a
  exact ⟨x,List.mem_cons_self,i,List.mem_cons_of_mem _ hi,fun e => fresh (e.symm ▸ hi),b,u⟩

theorem State.candidate (h : State f s w p q) (a : Shape f) (hp : parent x ∈ s) :
    f x ∈ opts w x := by
  have e := h.values (parent x)
  rw [ite_eq_left hp] at e
  have b := a.size x
  rw [opts,List.mem_map]
  refine ⟨f x/step x,List.mem_range.mpr ?_,?_⟩
  · unfold step;split_ifs <;> omega
  rw [e]
  unfold step parent
  split_ifs
  · have := a.eight x (x-8) (by omega)
    omega
  · have := a.four x (x-4) (by omega)
    omega
  simp [a.zero]

theorem State.free (h : State f s w p q) (a : Shape f) (hx : x<16) (fresh : x ∉ s) :
    q &&& bits x (f x)=0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and,Nat.zero_testBit]
  by_cases e : q.testBit k=true
  · obtain ⟨i,hi,j,hj,d,u,v⟩ := h.twice k e
    have ne : ¬Hit f x k := fun hit => a.safe x i j hx (h.small _ hi) (h.small _ hj)
      (fun z => fresh (z.symm ▸ hi)) (fun z => fresh (z.symm ▸ hj)) d (triple hit u v)
    simp [Hit] at ne
    simp [ne]
  simp [e]

#print axioms State.free
end Torus.BinaryThree.Test16
