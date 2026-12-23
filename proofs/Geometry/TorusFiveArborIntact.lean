import TorusFiveArborSite
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

variable {C:Policy p}

def Intact (p a d:ℕ) (C:Policy p) := ∀x<p^a,∀e<d,∀r:ZMod p,r≠0→C x e r=p^(a-1)

theorem noDebit (pre:Prefix p (a+1) (d+1) z) (hx:x<p^a) (nr:r≠0) (i:ZMod p):
    cross a d r z i x=0:=by
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro y hy
  apply ite_eq_right
  rintro ⟨ne,M⟩
  have E:=pre _ (put_lt i hx) _ (put_lt l (mem_range.mp hy))
  rw [matchAt,show 0+1+d=d+1 by omega,Int.modEq_iff_dvd] at M
  have G:=(dvd_sub_left E).mp M
  rw [pow_succ,mul_assoc] at G
  have F:=(mul_dvd_mul_iff_left (pow_ne_zero d (Int.natCast_ne_zero.mpr (prime p).ne_zero))).mp G
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at F
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sub,ZMod.natCast_zmod_val,put_cast,
    mul_eq_zero,sub_eq_zero] at F
  exact ne (F.resolve_left nr)

theorem Intact.step (I:Intact p (a+2) d C) (P:Prefix p (a+2) d z) (i:ZMod p):
    Intact p (a+1) d (next (a+1) z C i):=by
  intro x hx e he r nr
  have pr:Prefix p (a+2) (e+1) z:=fun _ h _ g=>(pow_dvd_pow _ he).trans (P _ h _ g)
  rw [next,I _ (put_lt i hx) _ he _ nr,noDebit pr hx nr,Nat.sub_zero]
  rw [show a+2-1=a+1 by omega,pow_succ,Nat.mul_div_cancel _ (prime p).pos,Nat.add_sub_cancel]

theorem bank_full (p a d:ℕ) : Intact p a d (bank p a):=fun _ _ _ _ _ _=>rfl

#print axioms Intact.step

end Torus.Pencil.Arbor
