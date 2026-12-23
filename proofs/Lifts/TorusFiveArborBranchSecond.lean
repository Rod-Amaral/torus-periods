import TorusFiveArborBranchRemove
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

open Torus.Mirror Torus.Mirror.Spin Torus.TwoRows
variable {e h:ZMod p→ι}

open Torus.Mirror.Spin.Mixing
variable {S T:Finset (ZMod p)} {c₀ l₀:ℕ}

open Torus.Mirror.Spin.Mixing.Branch
variable [Fintype ι]

open scoped Nat

theorem Whole.any_factor (G:Whole p m n f) (Q:q∈m.primeFactors) (N:0<n)
    (P:charge (ordProj[q] m*fee (ordCompl[q] m) n)≤p):Uniform p f:=by
  obtain ⟨A,B,C⟩:=Nat.mem_primeFactors.mp Q
  have E:ordProj[q] m*ordCompl[q] m=m:=by
    rw [mul_comm];exact Nat.div_mul_cancel (Nat.ordProj_dvd m q)
  have H:Whole p (ordProj[q] m*ordCompl[q] m) n f:=by rwa [E]
  exact H.remove_one A (A.factorization_pos_of_dvd C B) (Nat.coprime_ordCompl A C)
    (Nat.ordCompl_pos q C) N P

theorem Whole.two (G:Whole p (q^a*r^b) n f)
    (Q:q.Prime) (R:r.Prime) (A:0<a) (B:0<b) (C:q≠r) (N:0<n)
    (P:(576*(q^a*r^b)^2*(n.factorization r+1)^2+4)^4≤p):Uniform p f:=by
  apply G.remove_one Q A (((Nat.coprime_primes Q R).mpr C).pow_right b) (Nat.pow_pos R.pos) N
  have F₁:pay (r^b)=4:=by
    rw [pay,Nat.primeFactors_prime_pow B.ne' R,card_singleton];decide
  rw [Branch.charge,fee,F₁,slots,Nat.primeFactors_prime_pow B.ne' R,prod_singleton]
  convert P using 1
  ring

theorem Whole.second (G:Whole p (q^a*r^b) n f)
    (Q:q.Prime) (R:r.Prime) (A:0<a) (B:0<b) (C:q≠r) (N:0<n)
    (U:¬p∣(support p (p^2) f).card):
    p<(576*(q^a*r^b)^2*(min (n.factorization q) (n.factorization r)+1)^2+4)^4:=by
  by_contra! L
  have K:Uniform p f:=by
    rcases min_choice (n.factorization q) (n.factorization r) with H|H
    · rw [H,mul_comm (q^a)] at L
      rw [mul_comm (q^a)] at G
      exact G.two R Q B A C.symm N L
    rw [H] at L
    exact G.two Q R A B C N L
  exact U (by rw [K.count];exact dvd_mul_right _ _)

#print axioms Whole.any_factor
#print axioms Whole.second

end Torus.Projection.Box.Copies.Secant
