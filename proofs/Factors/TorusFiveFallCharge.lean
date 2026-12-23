import TorusFiveFallHeight
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {b j:ℕ}

def longWeight (p b:ℕ) (X Z:ℤ) :=
  ∑ j∈range b, if Exact p j X ∧ (p:ℤ)^(j+b) ∣ Z then p^j else 0

def longLoad (p a b:ℕ) (z:ℕ→ℤ) (x:ℕ) :=
  ∑ y∈range (p^a), longWeight p b ((y:ℤ)-x) (z y-z x)

theorem charge (lip : Lip p z) (le:b+1≤a) (x y:ℕ) :
    (∑ j∈range (b+1), if Exact p j ((y:ℤ)-x) then p^j else 0) ≤
    longWeight p (b+1) ((y:ℤ)-x) (z y-z x) +
    ∑ d∈range (b+1), ∑ r∈units p, wt a d r ((y:ℤ)-x) (z y-z x) := by
  let X : ℤ := (y:ℤ)-x
  let Z := z y-z x
  by_cases e : ∃ j∈range (b+1), Exact p j X
  · obtain ⟨j,hj,ex⟩ := e
    rw [sum_eq_single_of_mem j hj (fun k _ kj => ite_eq_right
      (fun h => kj (exact_unique h ex))),ite_eq_left ex]
    obtain ⟨⟨d,r⟩,ok,m⟩ := some_class ex (lip ex.1) b
    change matchAt p d j r X Z at m
    obtain ⟨lt,rr⟩ := allowed_iff.mp ok
    by_cases nz : r=0
    · have eq : d+1=b+1 := rr.resolve_left (by simpa using nz)
      subst r
      have dvd : (p:ℤ)^(j+(b+1)) ∣ Z := by
        have db : d=b := by omega
        simpa [matchAt,db,show j+1+b=j+(b+1) by omega,Int.modEq_zero_iff_dvd] using m
      apply le_trans _ (Nat.le_add_right _ _)
      unfold longWeight
      apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hj)
      exact le_of_eq (ite_eq_left ⟨ex,dvd⟩).symm
    apply le_trans _ (Nat.le_add_left _ _)
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr lt))
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_units.mpr nz))
    rw [wt_exact r d (lt_of_lt_of_le (mem_range.mp hj) le) ex,ite_eq_left m]
  push Not at e
  rw [sum_eq_zero (fun j hj => ite_eq_right (e j hj))]
  omega

#print axioms charge
end Torus.Pencil
