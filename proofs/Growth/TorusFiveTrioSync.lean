import TorusFiveRiseThird
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sync : ∀a b c d e:T,(∀r:T, r≠0→col2 a b c d e r≤3 ∧
    col0 c d e a r%3=col0 c d e b r%3 ∧
    col0 c d e a r%3=col1 a b e c r%3 ∧
    col0 c d e a r%3=col1 a b e d r%3) → a=e ∧ b=e ∧ c=e ∧ d=e := by decide

def Shared (z:ℕ→ℤ) (c:T) (D:ℕ) (u:ℤ) :=
  ∀i j:T,color z i j=c→(3:ℤ)^D∣z (put i j.val)-u

def readAt (z:ℕ→ℤ) (D:ℕ) (u:ℤ) (i j:T) := (((z (put i j.val)-u)/(3:ℤ)^D:ℤ):T)

variable {c:ZMod 3} {D:ℕ} {U:ℤ}

theorem shared_match (hz:Lip 3 z) (flat:¬Active (root 3 z))
    (B:Shared z c D U) (hd:2≤D) (eq:color z i j=c) (l t r:T) :
    matchAt 3 D 0 r ((put l t.val:ℤ)-put i j.val) (z (put l t.val)-z (put i j.val)) ↔
      color z l t=c ∧ readAt z D U l t=readAt z D U i j+r*(l-i) := by
  by_cases e:color z l t=c
  · have g:z (put l t.val)-z (put i j.val)=(3:ℤ)^D*
        ((z (put l t.val)-U)/(3:ℤ)^D-(z (put i j.val)-U)/(3:ℤ)^D):=by
      rw [mul_sub,Int.mul_ediv_cancel' (B _ _ e),Int.mul_ediv_cancel' (B _ _ eq)]
      ring
    rw [matchAt,Nat.cast_ofNat,g,mul_assoc,show 0+1+D=D+1 by omega,pow_succ,
      and_iff_right e]
    have m {A B:ℤ}:(3:ℤ)^D*A≡(3:ℤ)^D*B [ZMOD (3:ℤ)^D*3] ↔ A≡B [ZMOD 3] :=
      ⟨fun h=>Int.ModEq.mul_left_cancel' (by positivity:(3:ℤ)^D≠0) h,fun h=>h.mul_left'⟩
    rw [m,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
      ZMod.natCast_zmod_val,readAt,Nat.cast_ofNat]
    constructor <;> intro k <;> linear_combination k
  constructor
  · intro h
    apply False.elim
    apply e
    rw [←eq]
    apply (low_two hz flat i j l t).mp
    have q:=Int.modEq_iff_dvd.mp h
    have g:=dvd_sub_comm.mp ((pow_dvd_pow (3:ℤ) (by omega:D≤0+1+D)).trans q)
    rw [mul_assoc] at g
    exact (pow_dvd_pow _ hd).trans ((dvd_sub_left (dvd_mul_right _ _)).mp g)
  exact fun h=>(e h.1).elim

#print axioms sync
#print axioms shared_match

end Torus.Pencil.Trio
