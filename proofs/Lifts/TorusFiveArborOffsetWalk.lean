import TorusFiveArborOffsetInitial
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

namespace Scale
variable {u v w:ℕ}

theorem walk (L:r≤h) (A:2^u∣p-1):
    (∀w:ℕ,(2:ℤ)^w∣delta p h (u*h+r) ↔ (2:ℤ)^(u+w)∣delta p h r) ∧
    0<rem p h (u*h+r):=by
  induction u with
  | zero=>
    have T:p^r<base (p^h):=by
      have:=Nat.pow_le_pow_right (Fact.out:p.Prime).pos L
      unfold base
      omega
    simpa [rem,Nat.mod_eq_of_lt T] using pow_pos (Fact.out:p.Prime).pos r
  | succ u ih=>
    obtain ⟨B,_⟩:=ih ((pow_dvd_pow _ (Nat.le_succ u)).trans A)
    have V:=(B 1).mpr (first L A)
    rw [pow_one] at V
    obtain ⟨T,F⟩:=step V
    rw [Nat.succ_mul,add_comm (u*h) h,add_assoc]
    refine ⟨fun w=>?_,F⟩
    rw [show u.succ+w=u+(w+1) by omega,←B,pow_succ']
    conv => rhs; rw [←dvd_neg,←T]
    exact (mul_dvd_mul_iff_left (by decide:(2:ℤ)≠0)).symm

theorem before (H:0<h) (D:2^v∣p-1) (R:r≤v*h):
    (p^h*p^r)%base (p^h)≤p^h:=by
  by_cases Z:r=0
  · subst r
    simp only [pow_zero,mul_one]
    exact Nat.mod_le _ _
  obtain ⟨u,j,L,E,U⟩:∃u j,j≤h ∧ r=u*h+j ∧ u<v:=by
    refine ⟨(r-1)/h,(r-1)%h+1,(Nat.mod_lt _ H),?_,(Nat.div_lt_iff_lt_mul H).mpr (by omega)⟩
    have:=Nat.div_add_mod (r-1) h
    rw [mul_comm h] at this
    omega
  have K:2^(u+1)∣p-1:=(pow_dvd_pow _ U).trans D
  have S:=((walk L ((pow_dvd_pow _ (Nat.le_succ u)).trans K)).1 1).mpr (first L K)
  rw [pow_one,←E] at S
  have T:=odd_step (q:=p^r) (m:=p^h) (parity.mp S)
  unfold base at *
  omega

theorem turn_up (H:0<h) (D:2^v∣p-1) (N:¬2^(v+1)∣p-1):
    p^h<(p^h*p^(v*h+1))%base (p^h):=by
  obtain ⟨A,B⟩:=walk H D
  have Q:=mt (A 1).mp (first_exact H D N)
  rw [pow_one,parity] at Q
  apply even_step B
  unfold rem at Q
  omega

#print axioms before
#print axioms turn_up

end Scale

end Torus.Compression.Sums
