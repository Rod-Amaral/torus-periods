import TorusFiveArborIntact
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

variable {C:Policy p} {t:ℕ}

/-- An invariant on any fixed-size window can be tested after an arbitrary
number of restrictions. The capacities are untouched through digit d. -/
theorem Site.window (H:Site p (a+t+1) b z C)
    (I:Intact p (a+t+1) (d+t+1) C) (P:Prefix p (a+t+1) (d+t) z) :
    ∃ w D,Site p (a+1) b w D ∧ Intact p (a+1) (d+1) D ∧ Prefix p (a+1) d w:=by
  induction t generalizing C z with
  | zero=>exact ⟨z,C,H,I,P⟩
  | succ t ih=>
    have F:Intact p (a+t+2) (d+t+1) C:=fun _ hx _ he _ hn=>I _ hx _ (by omega) _ hn
    exact ih (H.step P.flat 0) (F.step P 0) (P.down H.ok.lip 0)

theorem reduceWindow (odd:2<p) (H:Feasible p (a+t+2) (2*(a+t+2)+1) z)
    (P:Prefix p (a+t+2) (d+t) z) :
    ∃ w D,Site p (a+2) (a+t+2) w D ∧ Intact p (a+2) (d+1) D ∧ Prefix p (a+2) d w:=by
  have E:=initialSite odd H
  generalize he:(a+t+2)=b at E
  have F:Site p (a+1+t+1) b z (bank p b):=by rwa [show a+1+t+1=b by omega]
  have J:Intact p (a+1+t+1) (d+t+1) (bank p b):=by
    rw [show a+1+t+1=b by omega];exact bank_full p b _
  have W:=F.window J (by rwa [show a+1+t+1=a+t+2 by omega])
  exact W

#print axioms Site.window
#print axioms reduceWindow

end Torus.Pencil.Arbor
