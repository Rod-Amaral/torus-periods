import TorusFiveTritStep
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w : ℕ} {u b c:ℤ}

def badge (r t:ℕ) : ℤ := if r%2=0 then (t:ℤ) else 2

def separation (x y r s w:ℕ) : Prop :=
  (r=s → x≠y) ∧ (r%2=s%2 → r%2≠w%2 → x=y)

set_option maxHeartbeats 1500000 in
theorem triple_code : ∀ r s w:Fin 3, ∀ x y z:Fin 2,
    separation x y r s w → separation y z s w r → separation z x w r s →
    ¬(3:ℤ)∣((s.val:ℤ)-r.val)*(badge w z-badge r x)-(badge s y-badge r x)*((w.val:ℤ)-r.val) := by
  unfold separation
  decide +kernel

theorem separate (ha:0<a) (hx:x<2^a) (hy:y<2^a)
    (lo:x%2=y%2) (far:x%2=z%2)
    (H:Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (mark a 2 e x r) (mark a 2 e y s) (mark a 2 e z w))
    (h:lockstep 2 x y z r s) : separation (x/2%2) (y/2%2) r s w := by
  refine ⟨?_,fun eq ne => side_step ha hx hy lo far eq ne H⟩
  intro eq same
  have v: (2:ℤ)^2 ∣ (y:ℤ)-x := by norm_num;omega
  exact (Nat.lt_irrefl _) (h eq 2 le_rfl v).1

#print axioms triple_code
#print axioms separate
end Torus.Interleave
