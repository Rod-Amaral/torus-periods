import TorusFiveCrossHoles
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c

variable (h:Stage c k q p f)
include h

theorem Stage.qsection (t w:Q) :
    Uniform (c*p) (c^k*p^2) (fun u:panel f t w=>f u.val) := by
  have H:=h.cap
  rw [mul_comm q c,mul_right_comm c q p,mul_comm (q^2) (c^k),
    mul_right_comm (c^k) (q^2) (p^2)] at H
  have co:(c*p*(c^k*p^2)).Coprime (q*q^2):=by
    have d:=(h.right.of_dvd_left (show q*q^2∣q*c*(q^2*c^k) by
      rw [mul_mul_mul_comm]; exact dvd_mul_right _ _))
    rw [mul_mul_mul_comm]
    exact h.left.symm.mul_left d.symm
  exact full H co (Nat.mul_pos h.small.pos (Tree.prime p).pos)
    (Tree.prime q).pos t w

theorem Stage.line (t:Q)
    (a:readout t (f j)=readout t (f i)) (b:readout t (f u)=readout t (f i))
    (ne:i≠j) (d:i≠u) (e:j≠u)
    (L:Line p (p^2) (f i) (f j) (f u)) : ¬Line c (c^k) (f i) (f j) (f u) := by
  let g (j:I) (y:readout t (f j)=readout t (f i)):panel f t (readout t (f i)):=
    ⟨j,mem_filter.mpr ⟨mem_univ _,y⟩⟩
  intro K
  exact (h.qsection t _).2 (g i rfl) (g j a) (g u b)
    (fun x=>ne (congrArg Subtype.val x)) (fun x=>d (congrArg Subtype.val x))
    (fun x=>e (congrArg Subtype.val x)) ((Torus.split h.minor _ _ _).mpr ⟨K,L⟩)

theorem Stage.pair_top (ne:col c (f i)≠col c (f j))
    (l:low p (f i)=low p (f j)) (e:col p (f i)=col p (f j)) :
    high p (f i)=high p (f j) := by
  apply row_high h.small (Tree.prime q).pos (rigid_prime h.large h.order)
    h.cap h.right h.left (h.size.trans h.order.le) l _ e
  intro a
  apply ne
  have b:=(ZMod.intCast_eq_intCast_iff _ _ _).mp a
  rw [Nat.cast_mul] at b
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (b.of_mul_left _)

#print axioms Stage.pair_top
end
end Torus.Transversal
