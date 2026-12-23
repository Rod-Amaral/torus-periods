import TorusFiveArborPackCount
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

omit [Fact p.Prime] in
theorem immediate (E:¬Y≡V [ZMOD p]):Gap p (a+1) 0 (X,Y) (U,V):=by
  refine ⟨0,Nat.succ_pos _,by simp,?_⟩
  simpa only [zero_add,pow_one,←Int.modEq_iff_dvd] using E

theorem nextDigit (E:Gap p (a+1) 0 (cols i,heights i) (cols j,heights j))
    (L:Branch.digit p heights i=Branch.digit p heights j):
    Branch.digit p cols i=Branch.digit p cols j ∧
    Gap p a 0 (tail p cols i,tail p heights i) (tail p cols j,tail p heights j):=by
  obtain ⟨b,K,T,N⟩:=E
  simp only [add_zero] at N
  cases b with
  | zero=>
    exfalso
    apply N
    rw [zero_add,pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    exact L
  | succ b=>
    have H:Branch.digit p cols i=Branch.digit p cols j:=by
      apply (ZMod.intCast_eq_intCast_iff ..).mpr
      exact Int.modEq_iff_dvd.mpr ((dvd_pow_self _ (Nat.succ_ne_zero b)).trans T)
    have G:(p:ℤ)≠0:=Int.natCast_ne_zero.mpr (prime p).ne_zero
    change (p:ℤ)^(b+1)∣cols j-cols i at T
    change ¬(p:ℤ)^(b+1+1)∣heights j-heights i at N
    rw [restore p cols i,restore p cols j,H,add_sub_add_left_eq_sub,←mul_sub,pow_succ',
      Int.mul_dvd_mul_iff_left G] at T
    rw [restore p heights i,restore p heights j,L,add_sub_add_left_eq_sub,←mul_sub,
      pow_succ' _ (b+1),Int.mul_dvd_mul_iff_left G] at N
    exact ⟨H,b,by omega,T,N⟩

theorem joinDigit (E:Gap p a 0 (tail p cols i,Y) (tail p cols j,V))
    (L:Branch.digit p cols i=Branch.digit p cols j) (b:ℤ):
    Gap p (a+1) 0 (cols i,b+p*Y) (cols j,b+p*V):=by
  obtain ⟨d,I,U,W⟩:=E
  refine ⟨d+1,by omega,?_,?_⟩
  · rw [show (cols j,b+(p:ℤ)*V).1=cols j from rfl,show (cols i,b+(p:ℤ)*Y).1=cols i from rfl,
      restore p cols i,restore p cols j,L,add_sub_add_left_eq_sub,pow_succ',←mul_sub]
    exact mul_dvd_mul_left _ U
  simp only [add_sub_add_left_eq_sub,←mul_sub,pow_succ' (p:ℤ) (d+1+0),
    Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)]
  exact W

#print axioms nextDigit
#print axioms joinDigit

end Packing

end Torus.Compression
