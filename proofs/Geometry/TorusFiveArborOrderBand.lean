import TorusFiveArborOrderFirst
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks
theorem origin (H:Feasible p (a+1) n z) (P:Prefix p (a+1) t z)
    (J₁:J≤a) (J₂:J≤t) (L:¬DecidedBy p (a+1) J (t+1) z):
    Peak p (a+1) J (t-J) z:=by
  induction J generalizing a n t z with
  | zero=>
    rw [Nat.sub_zero]
    exact start H P (fun Q=>L fun x hx y hy _=>Q x hx y hy)
  | succ J ih=>
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
    obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
    unfold DecidedBy at L
    push Not at L
    obtain ⟨x,hx,y,hy,A,B⟩:=L
    obtain ⟨i,u,U,rfl⟩:=breakdown hx
    obtain ⟨j,v,V,rfl⟩:=breakdown hy
    have X:=dvd_trans (pow_dvd_pow (p:ℤ) (by omega:1≤J+1)) A
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff] at X
    simp only [Int.cast_natCast,put_cast] at X
    subst j
    rw [dx,pow_succ',Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)] at A
    rw [dy H.lip,pow_succ',Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)] at B
    have R:=ih ((H.raise_height (Nat.le_succ n)).restrict i) (P.down H.lip i)
      (by omega:J≤a) (by omega:J≤t) (fun d=>B (d _ U _ V A))
    have Q:Within p (a:=a) 0 1 z (child z i) i.val:=by
      refine ⟨by simpa using i.val_lt,?_⟩
      intro x _ y _
      rw [pow_one,zero_add,pow_one]
      exact dy H.lip i x y
    simpa only [Nat.succ_sub_succ_eq_sub,Nat.one_add,Nat.zero_add] using R.up Q

omit [Fact p.Prime] in
theorem allDigits (p a t:ℕ) (z:ℕ→ℤ):DecidedBy p a a t z:=by
  intro x hx y hy Q
  rw [←Nat.cast_pow,←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at Q
  rw [Nat.ModEq.eq_of_lt_of_lt Q hx hy,sub_self]
  exact dvd_zero _

theorem used (H:Feasible p (a+1) n z) (P:Prefix p (a+1) t z)
    (B:¬Prefix p (a+1) (t+1) z):
    ∃b,b≤a ∧ b≤t ∧ DecidedBy p (a+1) (b+1) (t+1) z ∧
      ∀J≤b,Peak p (a+1) J (t-J) z:=by
  classical
  have E:∃j,DecidedBy p (a+1) (j+1) (t+1) z:=⟨a,allDigits _ _ _ _⟩
  have b₁:Nat.find E≤a:=Nat.find_min' E (allDigits _ _ _ _)
  have b₂:Nat.find E≤t:=Nat.find_min' E (fun _ _ _ _ Q=>H.lip Q)
  refine ⟨Nat.find E,b₁,b₂,Nat.find_spec E,?_⟩
  rintro (_|J) L
  · exact start H P B
  exact origin H P (by omega) (by omega) (Nat.find_min E (show J<Nat.find E by omega))

#print axioms origin
#print axioms used

end Orders

end Depth

end Torus.Pencil.Arbor
