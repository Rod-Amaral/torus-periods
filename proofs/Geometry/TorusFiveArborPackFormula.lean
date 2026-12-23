import TorusFiveArborPackPeriod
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
theorem binomial (p a n:ℕ):
    threshold p a n=∑i∈range (a+1),a.choose i*(p-1)^i*(n-i):=by
  induction a generalizing n with
  | zero=>simp [threshold]
  | succ a ih=>
    rw [step,ih n,ih (n-1)]
    have h: (∑i∈range (a+1),a.choose i*(p-1)^i*(n-i))=
        ∑i∈range (a+2),a.choose i*(p-1)^i*(n-i):=by
      rw [sum_range_succ _ (a+1)]
      simp
    rw [h,sum_range_succ' _ (a+1)]
    rw [sum_range_succ' _ (a+1),mul_sum]
    simp only [Nat.choose_zero_right,pow_zero,one_mul,Nat.sub_zero]
    rw [add_right_comm,←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.choose_succ_succ,pow_succ,Nat.sub_sub,add_comm 1 i]
    ring

#print axioms binomial

end Packing

end Torus.Compression
