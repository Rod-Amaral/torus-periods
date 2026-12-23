import TorusFiveArborPackSlice
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

theorem reuse (hr:0<r) (co:r.Coprime p) (ha:0<a)
    (Q:Amplifies r p a b) (U:2*r<threshold p a (p^d+1)):
    Bases r p a (b+d):=by
  intro s S
  have E:=divisor_coprime (prime p) co S
  have hs:=Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp S).1 (period_pos r)
  have K:=tau_spec (m:=r*p^a) (n:=s*p^b) (Nat.mul_pos hr (Nat.pow_pos (prime p).pos))
    (Nat.mul_pos hs (Nat.pow_pos (prime p).pos))
  rw [Q _ S] at K
  obtain ⟨g,G⟩:=K
  obtain ⟨W,_,C,L⟩:=(materialize ha E G).mp
    (automatic hr E G ((tau_bound r s).trans_lt U))
  exact ⟨_,C,L⟩

theorem growth (hr:0<r) (co:r.Coprime p) (ha:0<a)
    (U:2*r<threshold p a (p^d+1)) (hk:0<k):
    (exactFormula (r*p^(a+k))).factorization p≤
      a+((exactFormula (r*p^a)).factorization p+d)+heightIndex p k:=by
  have hm:1<r*p^a:=(Nat.one_lt_pow ha.ne' (prime p).one_lt).trans_le (Nat.le_mul_of_pos_left _ hr)
  obtain ⟨L,_⟩:=formula_period _ hm
  have Q:=amplifies_of_period (prime p) hr ha co hm L.1 le_rfl
  exact ((reuse hr co ha Q U).period hr co ha).2 k hk

theorem small (hr:0<r) (co:r.Coprime p) (ha:0<a) (U:2*r≤1+a*(p-1)) (hk:0<k):
    (exactFormula (r*p^(a+k))).factorization p≤
      a+(exactFormula (r*p^a)).factorization p+heightIndex p k:=by
  apply growth (d:=0) hr co ha _ hk
  rw [pow_zero,second]
  omega

#print axioms reuse
#print axioms growth
#print axioms small

end Packing

end Torus.Compression
