import TorusFiveSpineSide
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ}

theorem cascade (h:Feasible 3 A N Z) (le:N≤2*A+1)
    (u:Below 3 A N Z (a+4) (n+3) z) (m:Margin (a+2) (n+1) z r) (g:Save (a+2) b z)
    (hb:2≤b) (eq:n+3=a+4+(b+1)) :
    Prefix 3 (a+4) (a+2) z := by
  induction a generalizing n z with
  | zero=>exact m.outcome.resolve_right (g.exclude (u.valid h) m.flat hb eq)
  | succ a ih=>
    have H:=u.valid h
    have B:Prefix 3 (a+5) 2 z:=m.outcome.resolve_right (g.exclude H m.flat hb eq)
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    apply H.live_join m.flat m.live
    intro i
    have v:¬Active (root 3 (child z i)):=(lower_prefix H.lip B i).flat
    have M:Margin (a+2) (k+1) (child z i) r:=by
      refine ⟨H.restrict i,v,Below.no_exit (by decide) h le (u.branch i) (m.live i) v,m.ne,?_⟩
      intro x hx
      have l:=m.cap _ (put_lt i hx)
      rw [show a.succ+2+2=a+5 from rfl,show a.succ+2=a+3 from rfl,
        load_step H.lip,pow_succ' 3 (a+2)] at l
      rw [show a+2+2=a+4 from rfl]
      omega
    exact ih (u.branch i) M (g.move H.lip B i) (by omega)

theorem ordinary (h:Feasible 3 (a+5) (2*(a+5)+1) z)
    (y:Active (root 3 (child z l))) (il:i≠l) :
    Prefix 3 (a+4) (a+2) (child z i) := by
  have flat:=no_first h
  obtain ⟨r,H⟩:=neighbor (a:=a+1) h flat y il
  have B:=saved (a:=a+1) h flat y il
  exact cascade (a:=a) (n:=2*a+7) h le_rfl (Below.start.branch i) H B (by omega) (by omega)

#print axioms ordinary

end Torus.Pencil.Trio.Deeper
