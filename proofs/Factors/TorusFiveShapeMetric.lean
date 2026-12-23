import TorusFiveShapeDrop
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem Feasible.distance (h:Feasible 2 (a+3) (2*(a+3)-1) z)
    (hx:x<2^(a+3)) (hy:y<2^(a+3)) (le:j≤a) (ex:Exact 2 j ((y:ℤ)-x)) :
    Exact 2 (2*j) (z y-z x) := by
  induction j generalizing a z x y with
  | zero =>
    obtain ⟨i,x,_,rfl⟩:=breakdown hx
    obtain ⟨l,y,_,rfl⟩:=breakdown hy
    have ne : l≠i := by
      rintro rfl
      apply ex.2
      rw [dx];exact dvd_mul_right _ _
    exact ⟨by simp,h.alternate ne x y⟩
  | succ j ih =>
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
    rw [show a+1+3=a+4 by omega] at h hx hy
    obtain ⟨i,x,px,rfl⟩:=breakdown hx
    obtain ⟨l,y,py,rfl⟩:=breakdown hy
    have eq : l=i := by
      by_contra v
      exact odd_diff (Ne.symm v) x y ((dvd_pow_self _ (Nat.succ_ne_zero j)).trans ex.1)
    subst l
    have rel : Exact 2 j ((y:ℤ)-x) := by
      rw [Exact,dx,pow_succ' _ (j+1),pow_succ' _ j,mul_dvd_mul_iff_left
        (by decide:(↑(2:ℕ):ℤ)≠0),mul_dvd_mul_iff_left (by decide:(↑(2:ℕ):ℤ)≠0)] at ex
      rwa [Exact,pow_succ']
    have d:=ih (h.descend_binary i) px py (by omega) rel
    rw [Exact,h.descend_diff i px py,show 2*(j+1)=2+2*j by omega,
      Nat.add_assoc 2 (2*j) 1,pow_add,pow_add _ 2 (2*j+1)]
    change (4:ℤ)*_∣4*_ ∧ ¬(4:ℤ)*_∣4*_
    rwa [mul_dvd_mul_iff_left (by decide:(4:ℤ)≠0),mul_dvd_mul_iff_left (by decide:(4:ℤ)≠0)]

theorem Feasible.deep_bits (h:Feasible 2 (a+2) (2*(a+2)-1) z)
    (hx:x<2^(a+2)) (hy:y<2^(a+2)) (le:j≤a) (d:(2:ℤ)^j∣(y:ℤ)-x) :
    (2:ℤ)^(2*j)∣z y-z x := by
  induction j generalizing a z x y with
  | zero => simp
  | succ j ih =>
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
    rw [show a+1+2=a+3 by omega] at h hx hy
    obtain ⟨i,x,px,rfl⟩:=breakdown hx
    obtain ⟨l,y,py,rfl⟩:=breakdown hy
    have eq : l=i := by
      by_contra v
      exact odd_diff (Ne.symm v) x y ((dvd_pow_self _ (Nat.succ_ne_zero j)).trans d)
    subst l
    rw [dx,pow_succ',Nat.cast_ofNat,mul_dvd_mul_iff_left (by decide:(2:ℤ)≠0)] at d
    rw [h.descend_diff i px py,show 2*(j+1)=2+2*j by omega,pow_add]
    exact mul_dvd_mul_left (4:ℤ) (ih (h.descend_binary i) px py (by omega) d)

#print axioms Feasible.distance
#print axioms Feasible.deep_bits
end Torus.Pencil
