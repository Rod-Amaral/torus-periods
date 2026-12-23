import TorusFiveArborWeftOrder
namespace Torus.Pencil.Stagger
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b g x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {r:ZMod 3}

theorem different {p:ℕ} (X:x<p^m) (Y:y<p^m) (N:x≠y):
    ¬((p:ℤ)^m∣(y:ℤ)-x):=by
  intro V
  rw [←Nat.cast_pow] at V
  exact N ((Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr V)).eq_of_lt_of_lt X Y)

theorem index_below {p:ℕ} {u:ℤ} (N:¬(p:ℤ)^m∣u):
    ∃g<m,Exact p g u:=by
  induction m with
  | zero=>exact (N (by simp)).elim
  | succ m ih=>
    by_cases V:(p:ℤ)^m∣u
    · exact ⟨m,by omega,V,N⟩
    obtain ⟨g,G,H⟩:=ih V
    exact ⟨g,by omega,H⟩

theorem bit_index (X:x<3^(a+1)) (Y:y<3^(a+1)) (N:x≠y):
    ∃g<2*(a+1),Exact 2 g ((y:ℤ)-x):=
  index_below (different (X.trans_le (enough a)) (Y.trans_le (enough a)) N)

theorem third_bit {u v:ℤ} (U:Exact 2 g u) (V:Exact 2 g v):
    (2:ℤ)^(g+1)∣v-u:=by
  have P (r:ℤ) (E:Exact 2 g r):∃w:ℤ,r=2^g*w ∧ ¬2∣w:=by
    obtain ⟨w,W⟩:=E.1
    refine ⟨w,W,?_⟩
    intro I
    apply E.2
    rw [W,pow_succ]
    exact mul_dvd_mul_left _ I
  obtain ⟨b,B,K⟩:=P _ U
  obtain ⟨c,C,L⟩:=P _ V
  rw [C,B,←mul_sub,pow_succ]
  exact mul_dvd_mul_left _ (show (2:ℤ)∣c-b by omega)

theorem closer (X:x<3^(a+1)) (Y:y<3^(a+1)) (U:(2:ℤ)^(g+1)∣(y:ℤ)-x):
    (3:ℤ)^(a+(a+1)*g+(a+1))∣code a y-code a x:=by
  by_cases N:x=y
  · subst y;simp
  obtain ⟨j,J,E⟩:=bit_index X Y N
  have G:g+1≤j:=by
    by_contra! L
    exact E.2 ((pow_dvd_pow _ (show j+1≤g+1 by omega)).trans U)
  have :=Nat.mul_le_mul_left (a+1) G
  rw [mul_add,mul_one] at this
  exact (pow_dvd_pow _ (show a+(a+1)*g+(a+1)≤a+(a+1)*j by omega)).trans
    (code_exact X Y J E).1
end Torus.Pencil.Stagger
