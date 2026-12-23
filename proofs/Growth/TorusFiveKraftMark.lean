import TorusFiveLossMetric
import TorusFiveDepthAll
namespace Torus.Pencil.Coding
open Finset Torus.Tree Torus.Square
variable {p a n A N : ℕ} [Fact p.Prime] {z Z : ℕ → ℤ}

open Classical in
noncomputable def marks (p:ℕ) [Fact p.Prime] : ℕ → (ℕ→ℤ) → ℕ → ℕ
 | 0,_,_=>0
 | a+1,z,x=>(if Active (root p z) then 1 else 0)+marks p a (child z (x:ZMod p)) (x/p)

theorem none (lip:Lip p z) (q:Quiet p a z) (x:ℕ) : marks p a z x=0:=by
  induction a generalizing z x with
  | zero=>rfl
  | succ a ih=>
    rw [marks,ite_eq_right (Quiet.inactive lip q),
      ih (Lip.sub lip _) (Quiet.sub lip q _),zero_add]

theorem once (odd:2<p) (h:Feasible p A N Z) (le:N≤2*A+1)
    (u:Below p A N Z (a+1) n z) (live:¬Quiet p (a+1) z) (x:ℕ):
    marks p (a+1) z x=1:=by
  induction a generalizing z x n with
  | zero=>
    have act:Active (root p z):=Classical.byContradiction
      (fun flat=>live (all_quiet (u.valid h).lip flat (fun _=>zero_quiet p _)))
    rw [marks,ite_eq_left act,marks]
  | succ a ih=>
    have H:=u.valid h
    rw [marks]
    by_cases act:Active (root p z)
    · rw [ite_eq_left act,none (Lip.sub H.lip _) (no_second H.lip H.free act _),add_zero]
    cases n with
    | zero=>have:=H.high_odd odd;omega
    | succ n=>
      rw [ite_eq_right act,ih (u.branch _) (u.no_exit odd h le live act _),zero_add]

theorem unique_mark (odd:2<p) (h:Feasible p (a+2) (2*(a+2)+1) z) (x:ℕ) :
    marks p (a+2) z x=1:=
  once odd h le_rfl .start (not_quiet odd ⟨h.lip,h.free⟩) x

#print axioms unique_mark

end Torus.Pencil.Coding
