import TorusFiveRiseBill
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i l:ZMod p} {A N:ℕ} {Z:ℕ→ℤ}


theorem Feasible.critical_match (ha:0<a) (odd:2<p)
    (h:Feasible p (a+2) (2*(a+2)+1) z)
    (bi:Prefix p (a+1) d (child z i)) (bl:Prefix p (a+1) d (child z l))
    (li:l≠i) (eq:root p z l=root p z i) :
    z (put i 0)≡z (put l 0) [ZMOD (p:ℤ)^(d+1)] := by
  induction d with
  | zero=>
    rw [pow_one,←ZMod.intCast_eq_intCast_iff,residue h.lip,residue h.lip]
    exact eq.symm
  | succ d ih=>
    have cost:=odd_index (p:=p) (a:=a+1) (by omega) odd
    exact h.same_next ha (by omega) bi bl li
      (ih (bi.lower (Nat.le_succ d)) (bl.lower (Nat.le_succ d)))

theorem Feasible.ternary_pair
    (h:Feasible 3 (a+3) (2*(a+3)+1) z) (act:Active (root 3 z)) :
    ∃i l:ZMod 3,l≠i ∧ ∃v:ℤ,∀s:ZMod 3,s=i ∨ s=l→
      ∀x<3^(a+2),z (put s x)≡v [ZMOD (3:ℤ)^(a+2)] := by
  obtain ⟨i,l,li,e⟩:=h.duplicate (by decide)
  have f:=Below.ternary_branch h le_rfl .start act li e
  have g:=Below.ternary_branch h le_rfl .start act li.symm e.symm
  have m:=h.critical_match (a:=a+1) (Nat.succ_pos a) (by decide) f g li e
  have pos:=Nat.pow_pos (prime 3).pos (n:=a+2)
  refine ⟨i,l,li,z (put i 0),?_⟩
  intro s ne x hx
  rcases ne with rfl|rfl
  · exact f.mod_put h.lip hx pos
  exact (g.mod_put h.lip hx pos).trans m.symm

#print axioms Feasible.ternary_pair

end Torus.Pencil
