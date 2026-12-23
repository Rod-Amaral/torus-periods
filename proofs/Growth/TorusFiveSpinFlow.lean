import TorusFiveSpinPrefix
import TorusFiveChordConflict
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Strips Torus.Stack
variable {a b c d q n:ℕ} {I:Type} [Fintype I] {G:I→Point}
variable {i j:I} {A B:ZMod p→I}

theorem clear_of (g:Flow (a*c) b p G i A) (v:Flow (a*c) b p G j B)
    (h:Uniform (a*c*p) (b*c^k*p^2) G) (cp:(a*c*(b*c^k)).Coprime (p*p^2))
    (co:(a*b).Coprime (c*c^k)) (l:low p (G i)=low p (G j))
    (ne:col (a*c) (G i)≠col (a*c) (G j)) :
    Clear c k (curve p G A) (curve p G B) (G ∘ A) (G ∘ B) := by
  have eq (t x:F) := (ZMod.intCast_eq_intCast_iff _ _ _).mp
    ((g.col_eq t).trans (g.col_eq x).symm)
  constructor
  · intro t x
    have e:=eq t x
    rw [Nat.cast_mul] at e
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (e.of_mul_left _)
  intro t x s tx w L
  have diff (r:F) : A r≠B s := by
    intro q;apply ne
    rw [←g.col_eq r,←v.col_eq s,q]
  have z:A t≠A x:=fun h=>tx ((g.at_r t).symm.trans
    ((congrArg (fun i=>col p (G i)) h).trans (g.at_r x)))
  apply h.2 (A t) (A x) (B s) z (diff t) (diff x)
  apply (Torus.split cp _ _ _).mpr
  constructor
  · apply (Torus.split co _ _ _).mpr
    have e:=eq t x
    rw [Nat.cast_mul] at e
    exact ⟨same_line ((ZMod.intCast_eq_intCast_iff _ _ a).mpr (e.of_mul_right _))
      ((g.height t).trans (g.height x).symm),L⟩
  apply Chord.lift ((g.mark x).trans (g.mark t).symm)
    ((v.mark s).trans (l.symm.trans (g.mark t).symm))
  rw [g.at_r,g.at_r,v.at_r];exact w

#print axioms clear_of
end
end Torus.Mirror.Spin
