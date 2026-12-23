import TorusFiveTrioCross
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem three_cost : heightIndex 3 3=7 := by
  rw [heightIndex,formula_all_prime_cubes (prime 3),Nat.factorization_pow_self (prime 3)]
  decide

theorem fixed_low (hz:Lip 3 z) (v:¬Active (root 3 z)) (a:ℕ) : Prefix 3 (a+1) 1 z := by
  intro x hx y hy
  obtain ⟨i,u,_,rfl⟩:=breakdown hx
  obtain ⟨j,w,_,rfl⟩:=breakdown hy
  rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,residue hz,residue hz]
  exact Classical.byContradiction (fun g=>v ⟨i,j,g⟩)

theorem constant_limit (h:Feasible 3 (a+2) (2*(a+2)+1) z) (ha:0<a)
    (floor:2*(a+1)+1≤heightIndex 3 (a+1)) (flat:¬Active (root 3 z))
    (v:¬Active (root 3 (child z i))) (nr:r≠0) (j:T) :
    cross 1 1 r z i j.val≤1 := by
  have B:=fixed_low (Lip.sub h.lip i) v a
  have d:=h.cross_half ha (d:=1) (by omega) B nr
  have s:=B.cross_eq h.lip (Nat.pow_pos (by decide:0<3) (n:=a+1))
    (put_lt j (Nat.pow_pos (by decide:0<3) (n:=a))) r
  rw [s,scale_cross h.lip flat,pow_succ'] at d
  rw [←mul_assoc] at d
  have:=Nat.le_of_mul_le_mul_right d (Nat.pow_pos (by decide:0<3))
  omega

theorem common_value (h:Feasible 3 (a+2) (2*(a+2)+1) z) (ha:0<a)
    (floor:2*(a+1)+1≤heightIndex 3 (a+1)) (flat:¬Active (root 3 z))
    (v:¬Active (root 3 (child z i))) (li:l≠i) (si:s≠i) (sl:s≠l)
    (ut:u≠t) (e:color z l u=color z l t) (j:T) : color z l t=color z i j := by
  by_contra ne
  let r:=(color z l t-color z i j)/(l-i)
  have nr:r≠0:=div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li)
  have m:=constant_limit h ha floor flat v nr j
  have g:color z i j+r*(l-i)=color z l t:=by
    unfold r
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr li)]
    ring
  rw [hits h.lip flat li si sl j r,g] at m
  have:=at_least t u ut e
  omega

#print axioms common_value

end Torus.Pencil.Trio
