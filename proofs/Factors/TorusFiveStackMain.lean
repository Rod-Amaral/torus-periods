import TorusFiveStackChain
namespace Torus.Stack
open Finset Strips
open scoped Classical
variable {a b c d m n p q : ℕ} {I : Type} [Fintype I] {f : I→Point}


variable {l:List ℕ}

theorem one : Basis 1 1 := by
  refine ⟨Nat.one_pos,Nat.one_pos,one_column Nat.one_pos,?_⟩
  intro p hp big
  let _ : Fact p.Prime:=⟨hp⟩
  exact ⟨by simp,rigid_one (by omega)⟩

theorem Basis.test_iff (B:Basis a b) (ord:Ordered l) :
    tau (a*l.prod) (b*l.prod^2)=2*(a*l.prod) ↔ Spaced a l := by
  induction l with
  | nil => simp [B.peak,Spaced]
  | cons p l ih =>
    rw [Ordered] at ord
    obtain ⟨hp,big,lt,tail⟩:=ord
    let _ : Fact p.Prime:=⟨hp⟩
    obtain ⟨co,s⟩:=B.join tail hp big lt
    have e:=tail.pos
    rw [width_cons,height_cons,Spaced,s.maximum_iff (Nat.mul_pos B.width e)
      (Nat.mul_pos B.height (Nat.pow_pos e)) (by omega) co,ih tail]

theorem square_test (ord:Ordered l) :
    tau l.prod (l.prod^2)=2*l.prod ↔ Spaced 1 l := by
  simpa only [one_mul] using one.test_iff ord

theorem Basis.last (B:Basis a b) (ord:Ordered (p::l)) (prev:Spaced a l) :
    (exactFormula (a*(p::l).prod)).factorization p=2 ↔ 2*(a*l.prod)≤p := by
  rw [Ordered] at ord
  obtain ⟨hp,big,lt,tail⟩:=ord
  let _ : Fact p.Prime:=⟨hp⟩
  obtain ⟨co,s⟩:=B.join tail hp big lt
  rw [width_cons]
  exact s.transition (Nat.mul_pos B.width tail.pos)
    (Nat.mul_pos B.height (Nat.pow_pos tail.pos)) (by omega) co ((B.test_iff tail).mpr prev)

theorem room (prev:Spaced a l) (lt:∀ q∈l,q<p) (h:l≠[] ∨ 2*a≤p^2) :
    2*(a*l.prod)≤p^2 := by
  cases l with
  | nil => simpa using h.resolve_left (by simp)
  | cons q l =>
    rw [Spaced] at prev
    rw [width_cons,←mul_assoc]
    exact (Nat.mul_le_mul_right q prev.2).trans (by
      rw [←pow_two];exact Nat.pow_le_pow_left (lt q List.mem_cons_self).le _)

theorem Basis.outer (B:Basis a b) (ord:Ordered (p::l)) (prev:Spaced a l)
    (h:l≠[] ∨ 2*a≤p^2) :
    (exactFormula (a*(p::l).prod)).factorization p=if 2*(a*l.prod)≤p then 2 else 3 := by
  rw [Ordered] at ord
  obtain ⟨hp,big,lt,tail⟩:=ord
  let _ : Fact p.Prime:=⟨hp⟩
  obtain ⟨co,s⟩:=B.join tail hp big lt
  rw [width_cons]
  exact s.exact (Nat.mul_pos B.width tail.pos)
    (Nat.mul_pos B.height (Nat.pow_pos tail.pos)) (by omega) co ((B.test_iff tail).mpr prev)
    (room prev lt h)

theorem largest_prime (ord:Ordered (p::l)) (prev:Spaced 1 l) :
    (exactFormula (p::l).prod).factorization p=if 2*l.prod≤p then 2 else 3 := by
  have hp:43≤p:=by rw [Ordered] at ord; exact ord.2.1
  simpa only [one_mul] using one.outer ord prev (Or.inr (by nlinarith))

#print axioms Basis.test_iff
#print axioms square_test
#print axioms largest_prime
end Torus.Stack
