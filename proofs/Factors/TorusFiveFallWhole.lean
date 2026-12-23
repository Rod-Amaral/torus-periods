import TorusFiveFallAbsent
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

theorem whole_branch (h : Free p (a+1) n z) (lip : Lip p z) {i l r : F}
    (nr : r≠0) (li : l≠i) {x:ℕ} (hx:x<p^a) {d:ℕ}
    (all : ∀ y<p^a, matchAt p d 0 r ((put l y:ℤ)-put i x)
      (z (put l y)-z (put i x))) :
    load a d r (child z i) x=0 := by
  have heavy : p^a≤cross a d r z i x := by
    unfold cross
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l))
    have each (y:ℕ) (hy:y∈range (p^a)) : l≠i ∧ matchAt p d 0 r ((put l y:ℤ)-put i x)
        (z (put l y)-z (put i x)) := ⟨li,all y (mem_range.mp hy)⟩
    rw [sum_congr rfl (g:=fun _ => (1:ℕ)) (fun y hy => ite_eq_left (each y hy))]
    simp
  have le := load_any (d:=d) h (put_lt i hx) nr
  rw [load_step lip] at le
  exact (mul_eq_zero.mp (show p*load a d r (child z i) x=0 by omega)).resolve_left (prime p).ne_zero

theorem flat_const (lip : Lip p z) (flat : ¬Active (root p z)) (x:ℕ) :
    (z x:F)=root p z 0 := by
  have same : root p z (x:F)=root p z 0 := by by_contra v;exact flat ⟨_,_,v⟩
  have e := residue lip (x:F) (x/p)
  rw [show put (x:F) (x/p)=x by simp [put,ZMod.val_natCast,Nat.mod_add_div]] at e
  exact e.trans same

#print axioms whole_branch
#print axioms flat_const
end Torus.Pencil
