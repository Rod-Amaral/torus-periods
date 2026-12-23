import TorusFivePinNext
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

variable {A N:ℕ} {Z:ℕ→ℤ}
variable (P:Window A N Z a n z)
include P

theorem Window.close
    (y:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j) (hd:d≤a+2) :
    (child z i) (put j 0)≡(child z i) (put t 0) [ZMOD (3:ℤ)^(d+1)] := by
  have H:=P.valid.restrict i
  have p:=Below.ternary_branch P.top P.bound (P.sub.branch i) y tj same
  have q:=Below.ternary_branch P.top P.bound (P.sub.branch i) y tj.symm same.symm
  induction d with
  | zero=>
    rw [pow_one,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff,residue H.lip,residue H.lip]
    exact same.symm
  | succ d ih=>
    have e:=ih (by omega)
    exact H.quiet_next (no_second H.lip H.free y j) (P.awake y tj same)
      (p.lower hd) (q.lower hd) tj e

theorem Window.share
    (y:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j)
    (u:T) (e:u=j ∨ u=t) (hx:x<3^(a+3)) :
    z (put i (put u x))≡z (put i (put j 0)) [ZMOD (3:ℤ)^(a+4)] := by
  have H:=P.valid.restrict i
  have g:(child z i) (put u x)≡(child z i) (put j 0) [ZMOD (3:ℤ)^(a+3)] := by
    have pos:=Nat.pow_pos (by decide:0<3) (n:=a+3)
    rcases e with rfl|rfl
    · exact (Below.ternary_branch P.top P.bound (P.sub.branch i) y tj same).mod_put H.lip hx pos
    exact ((Below.ternary_branch P.top P.bound (P.sub.branch i) y tj.symm same.symm).mod_put
      H.lip hx pos).trans (P.close y tj same le_rfl).symm
  rw [Int.modEq_iff_dvd,dy P.valid.lip,pow_succ']
  exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp g)

theorem Window.vote
    (y:Active (root 3 (child z l))) (tj:t≠j) (same:color z l t=color z l j) (il:i≠l)
    (bi:Prefix 3 (a+4) d (child z i)) (hd:d≤a+3) :
    z (put i 0)≡z (put l (put j 0)) [ZMOD (3:ℤ)^(d+1)] := by
  have w:=P.block.live i
  induction d with
  | zero=>
    rw [pow_one,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff,residue P.valid.lip,residue P.valid.lip]
    exact Classical.byContradiction fun g=>P.flat ⟨_,_,g⟩
  | succ d ih=>
    refine P.valid.match_large w (by omega) bi (S:={j,t}) (by simp [tj.symm]) ?_
      il.symm (ih (bi.lower (Nat.le_succ d)) (by omega))
    intro k hk u hu
    simp only [mem_insert,mem_singleton] at hk
    exact (P.share y tj same k hk hu).of_dvd (pow_dvd_pow _ (by omega))

#print axioms Window.vote

end Torus.Pencil.Trio.Deeper
