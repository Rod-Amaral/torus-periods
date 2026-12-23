import TorusFiveNextPacked
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem twin_close (h:Feasible 3 (a+4) (2*(a+4)+1) z) (flat:¬Active (root 3 z))
    (y:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j) (hd:d≤a+1) :
    (child z i) (put j 0)≡(child z i) (put t 0) [ZMOD (3:ℤ)^(d+1)] := by
  have H:=h.restrict i
  have p:=Below.ternary_branch h le_rfl (Below.start.branch i) y tj same
  have q:=Below.ternary_branch h le_rfl (Below.start.branch i) y tj.symm same.symm
  induction d with
  | zero=>
    rw [pow_one,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff,residue H.lip,residue H.lip]
    exact same.symm
  | succ d ih=>
    have e:=ih (by omega)
    cases d with
    | zero=>
      exact H.busy_next (no_second H.lip H.free y j) (twin_live h flat y tj same)
        (p.lower hd) (q.lower hd) tj e
    | succ d=>
      have f:=odd_index (p:=3) (a:=a+2) (by omega) (by decide)
      rw [show a+2=a+1+1 from rfl] at f
      exact H.same_next (a:=a+1) (n:=2*a+7) (by omega) (le_trans (by omega) (Nat.add_le_add_right f _)) (p.lower hd) (q.lower hd) tj e

theorem twin_share (h:Feasible 3 (a+4) (2*(a+4)+1) z) (flat:¬Active (root 3 z))
    (y:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j)
    (u:T) (e:u=j ∨ u=t) (hx:x<3^(a+2)) :
    z (put i (put u x))≡z (put i (put j 0)) [ZMOD (3:ℤ)^(a+3)] := by
  have H:=h.restrict i
  have g:(child z i) (put u x)≡(child z i) (put j 0) [ZMOD (3:ℤ)^(a+2)] := by
    have pos:=Nat.pow_pos (by decide:0<3) (n:=a+2)
    rcases e with rfl|rfl
    · exact (Below.ternary_branch h le_rfl (Below.start.branch i) y tj same).mod_put H.lip hx pos
    exact ((Below.ternary_branch h le_rfl (Below.start.branch i) y tj.symm same.symm).mod_put
      H.lip hx pos).trans (twin_close h flat y tj same le_rfl).symm
  rw [Int.modEq_iff_dvd,dy h.lip,pow_succ']
  exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp g)

#print axioms twin_share

end Torus.Pencil.Trio
