import TorusFiveArborLevel729
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

def Short (p a d:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<p^a,∀y<p^a,∀j<a,Exact p j ((y:ℤ)-x) → ¬(p:ℤ)^(j+d)∣z y-z x

omit [Fact p.Prime] in
theorem order_below {X:ℤ} (D:¬ (p:ℤ)^a∣X):∃j<a,Exact p j X:=by
  induction a with
  | zero=>simp at D
  | succ a ih=>
    by_cases Q:(p:ℤ)^a∣X
    · exact ⟨a,Nat.lt_succ_self _,Q,D⟩
    obtain ⟨j,J,E⟩:=ih Q
    exact ⟨j,by omega,E⟩

theorem short_iff (z:ℕ→ℤ):
    Short p a (d+1) z ↔ ∀x<p^a,load a d (0:ZMod p) z x=0:=by
  have E (j x y:ℕ):matchAt p d j (0:ZMod p) ((y:ℤ)-x) (z y-z x) ↔
      (p:ℤ)^(j+(d+1))∣z y-z x:=by
    simp [matchAt,Int.modEq_zero_iff_dvd,show j+1+d=j+(d+1) by omega]
  constructor
  · intro H x X
    apply sum_eq_zero
    intro y Y
    apply sum_eq_zero
    intro j J
    exact ite_eq_right (fun L=>H x X y (mem_range.mp Y) j (mem_range.mp J) L.1 ((E j x y).mp L.2))
  intro H x X y Y j J B A
  have T:=H x X
  have Q:=single_le_sum (f:=fun y:ℕ=>wt a d (0:ZMod p) ((y:ℤ)-x) (z y-z x))
    (fun _ _=>Nat.zero_le _) (mem_range.mpr Y)
  rw [wt_exact _ d J B,ite_eq_left ((E j x y).mpr A)] at Q
  exact (Nat.pow_pos (prime p).pos (n:=j)).not_ge (Q.trans_eq T)

def join (p a d:ℕ) (z w:ℕ→ℤ) (x:ℕ):ℤ:=z (x%p^a)+(p:ℤ)^(a+d)*w (x/p^a)

omit [Fact p.Prime] in
theorem leading (x:ℕ):
    join p a d z w x ≡ z (x%p^a) [ZMOD (p:ℤ)^(a+d)]:=by
  exact low_dvd (dvd_refl _)

omit [Fact p.Prime] in
theorem strip (X:x%p^a=y%p^a):
    join p a d z w y-join p a d z w x=(p:ℤ)^(a+d)*(w (y/p^a)-w (x/p^a)):=by
  simp only [join,X,mul_sub,add_sub_add_left_eq_sub]

omit [Fact p.Prime] in
theorem suffix (X:x%p^a=y%p^a):
    (y:ℤ)-x=(p:ℤ)^a*(↑(y/p^a)-(↑(x/p^a):ℤ)):=by
  rw [←Int.natCast_pow]
  exact diff_digit X.symm

#print axioms short_iff

end Chain

end Torus
