import TorusFiveCoreFloor
namespace Torus.Stack
open Finset Pencil Distribution
open scoped Classical
variable {a b d m n p q r P : ℕ} {l:List ℕ} {s:Finset ℕ}


variable {k:ℕ}

theorem order_set (large:∀ p∈s,p.Prime ∧ 43≤p) :
    ∃ l:List ℕ, Ordered l ∧ (∀ p,p∈l ↔ p∈s) ∧ l.prod=∏ p∈s,p := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne:s.Nonempty
    · let q:=s.max' ne
      have mem:q∈s:=s.max'_mem ne
      obtain ⟨l,o,e,t⟩:=ih (s.erase q) (erase_ssubset mem)
        (fun p h=>large p (mem_of_mem_erase h))
      refine ⟨q::l,⟨(large q mem).1,(large q mem).2,?_,o⟩,?_,?_⟩
      · intro p hp
        obtain ⟨n,h⟩:=mem_erase.mp ((e p).mp hp)
        exact lt_of_le_of_ne (le_max' _ _ h) n
      · intro p
        rw [List.mem_cons,e,mem_erase]
        by_cases f:p=q
        · subst p;simp [mem]
        simp [f]
      rw [List.prod_cons,t,mul_prod_erase _ (fun p=>p) mem]
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨[],trivial,by simp,by simp⟩

theorem Ordered.factor (ord:Ordered l) (hp:p.Prime) (d:p∣l.prod) : p∈l := by
  induction l with
  | nil => exact (hp.not_dvd_one d).elim
  | cons q l ih =>
    rw [Ordered] at ord
    rw [List.prod_cons] at d
    rcases hp.dvd_mul.mp d with g|g
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp ord.1).mp g))
    exact List.mem_cons.mpr (.inr (ih ord.2.2.2 g))

theorem Ordered.each (ord:Ordered l) (mem:p∈l) : p.Prime ∧ 43≤p := by
  induction l with
  | nil => simp at mem
  | cons q l ih =>
    rw [Ordered] at ord
    rcases List.mem_cons.mp mem with rfl|e
    · exact ⟨ord.1,ord.2.1⟩
    exact ih ord.2.2.2 e

theorem Ordered.dvd (ord:Ordered l) (all:∀ p∈l, p∣m) : l.prod∣m := by
  induction l with
  | nil=>simp
  | cons q l ih =>
    rw [Ordered] at ord
    rw [List.prod_cons,mul_comm]
    exact (ord.2.2.2.coprime ord.1 ord.2.2.1).mul_dvd_of_dvd_of_dvd
      (ih ord.2.2.2 (fun p h=>all p (List.mem_cons_of_mem q h))) (all q List.mem_cons_self)

theorem Ordered.bounded (ord:Ordered l) (sp:Spaced 1 l) (P2:2≤P) (top:∀p∈l,p≤P) :
    2*l.prod ≤ P^2 := by
  cases l with
  | nil => simp;nlinarith
  | cons q l =>
    rw [Spaced] at sp
    rw [List.prod_cons,mul_comm q,←mul_assoc]
    rw [one_mul] at sp
    exact (Nat.mul_le_mul_right q sp.2).trans (by
      rw [←pow_two];exact Nat.pow_le_pow_left (top q List.mem_cons_self) _)

#print axioms order_set
#print axioms Ordered.bounded
end Torus.Stack
