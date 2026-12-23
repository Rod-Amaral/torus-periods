import TorusFiveArborPoolLevel
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

namespace Profile
open Torus.Compression.Sums
variable {x y u v:ℕ}

theorem local_bound (H:Test p (k+1) S cols n) (B:p^(k+1)*n<S.card+p)
    (D:r+d=k) (x:ZMod p):
    level p r d (child p S cols x) (tail p cols)<(child p S cols x).card+p:=by
  have K:=H r (d+1) (by omega)
  rw [level] at K
  by_contra! R
  let L:=fun i:ZMod p=>level p r d (child p S cols i) (tail p cols)
  let c:=fun i:ZMod p=>(child p S cols i).card
  have V:∑i:ZMod p,(c i+if i=x then p else 0)≤∑i:ZMod p,L i:=by
    apply sum_le_sum
    intro i _
    by_cases M:i=x
    · simpa only [M,ite_true,c,L] using R
    simpa only [ite_eq_right M,add_zero] using
      (size (p:=p) (r:=r) d (child p S cols i) (tail p cols))
  rw [sum_add_distrib] at V
  have W:S.card+p≤p^(k+1)*n:=by simpa [c,total] using V.trans K
  exact B.not_ge W

omit [Fact p.Prime] in
theorem step (A:p∣x) (B:p∣y) (T:x<y+p):x≤y:=by
  obtain ⟨a,rfl⟩:=A
  obtain ⟨b,rfl⟩:=B
  by_contra! R
  have K:=Nat.lt_of_mul_lt_mul_left R
  have V:=Nat.mul_le_mul_left p K
  rw [Nat.mul_succ] at V
  exact T.not_ge V

theorem descend (H:Test p (k+1) S cols n) (B:p^(k+1)*n<S.card+p) (x:ZMod p):
    Test p k (child p S cols x) (tail p cols) (Sums.units p k (child p S cols x).card):=by
  intro r d D
  have U:=(units_le (p:=p) (h:=k) (a:=(child p S cols x).card)).mp le_rfl
  by_cases Z:r=0
  · rw [Z,zero]
    exact U
  have M:p∣p^r:=dvd_pow_self _ Z
  exact step (M.trans (multiple _ _ _))
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega:k≠0)) _)
    ((local_bound H B D x).trans_le (Nat.add_le_add_right U p))

theorem enough (B:p^k*n<S.card+p) (H:Test p k S cols n):need p k S cols≤n:=by
  induction k generalizing n S cols with
  | zero=>
    have T:=H 0 0 rfl
    simpa only [zero,need,pow_zero,one_mul] using T
  | succ k ih=>
    rw [need,ceil_iff]
    have K:=H k 1 rfl
    simp only [level,←mul_sum,pow_succ,mul_assoc] at K
    rw [mul_comm n]
    apply le_trans _ (Nat.le_of_mul_le_mul_left K (pow_pos (Fact.out:p.Prime).pos _))
    apply sum_le_sum
    intro x _
    exact ih (by simpa only [level] using local_bound H B (r:=k) (d:=0) rfl x) (descend H B x)

theorem iff_test (B:p^k*n<S.card+p):
    need p k S cols≤n ↔ Test p k S cols n:=
  ⟨fun V _ _ D=>(weight D).trans (Nat.mul_le_mul_left _ V),enough B⟩

#print axioms iff_test

end Profile

end Packing

end Torus.Compression
