import TorusFiveArborWeftFree
namespace Torus.Pencil.Stagger
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b g x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {r:ZMod 3}

theorem val_prime (R:r≠0):Exact 3 0 (r.val:ℤ):=by
  rw [Exact,pow_zero,pow_one]
  refine ⟨one_dvd _,?_⟩
  intro K
  have E:((r.val:ℤ):ZMod 3)=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr K
  exact R (by simpa using E)

theorem slope {X Z:ℤ} (R:r≠0) (E:Exact 3 j X) (M:matchAt 3 d j r X Z):
    Exact 3 (d+j) Z:=by
  have P:Exact 3 j ((r.val:ℤ)*X):=by
    refine ⟨dvd_mul_of_dvd_right E.1 _,fun L=>E.2 ?_⟩
    rw [←zero_add (j+1)] at L
    exact precision (val_prime R) (by rwa [mul_comm])
  rw [matchAt,show j+1+d=d+j+1 by omega,mul_assoc] at M
  have J:=Int.modEq_iff_dvd.mp M.symm
  have K:(3:ℤ)^(d+j)∣((3:ℕ):ℤ)^d*(r.val*X):=by
    rw [pow_add]
    exact mul_dvd_mul_left _ P.1
  constructor
  · have L:=dvd_add ((pow_dvd_pow _ (Nat.le_succ _)).trans J) K
    rwa [sub_add_cancel] at L
  intro V
  have L:=dvd_sub V J
  rw [sub_sub_cancel,add_assoc,pow_add] at L
  exact P.2 ((mul_dvd_mul_iff_left (pow_ne_zero _ (by decide:(3:ℤ)≠0))).mp L)

theorem hit_index (X:x<3^(a+1)) (Y:y<3^(a+1)) (R:r≠0)
    (E:Exact 3 j ((y:ℤ)-x))
    (M:matchAt 3 d j r ((y:ℤ)-x) (code a y-code a x)):
    ∃g<2*(a+1),Exact 2 g ((y:ℤ)-x) ∧ d+j=a+(a+1)*g:=by
  have N:x≠y:=by rintro rfl;exact E.2 (by simp)
  obtain ⟨g,G,V⟩:=bit_index X Y N
  exact ⟨g,G,V,exact_unique (slope R E M) (code_exact X Y G V)⟩

theorem top_empty (X:x<3^(a+1)) (Y:y<3^(a+1)) (W:(a+1)*(2*(a+1))≤d+1)
    (E:Exact 3 j ((y:ℤ)-x))
    (M:matchAt 3 d j 0 ((y:ℤ)-x) (code a y-code a x)):False:=by
  have N:x≠y:=by rintro rfl;exact E.2 (by simp)
  obtain ⟨g,G,V⟩:=bit_index X Y N
  have P:=Nat.mul_le_mul_left (a+1) G
  rw [Nat.succ_eq_add_one,mul_add,mul_one] at P
  apply (code_exact X Y G V).2
  apply (pow_dvd_pow _ (by omega:a+(a+1)*g+1≤j+1+d)).trans
  rw [←dvd_neg,neg_sub]
  simpa [matchAt,Int.modEq_iff_dvd] using M
end Torus.Pencil.Stagger
