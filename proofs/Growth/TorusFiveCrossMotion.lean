import TorusFiveCrossStage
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


theorem Stage.fixed (x:col c (f j)=col c (f i)) (e:col q (f j)=col q (f i))
    (v:low q (f j)=low q (f i)) : low p (f j)=low p (f i) := by
  let a:portion f (col c (f i)):=⟨i,part.mpr rfl⟩
  let b:portion f (col c (f i)):=⟨j,part.mpr x⟩
  exact (h.board _).fixed (i:=b) (j:=a) e v

theorem Stage.hit (u:I) (t w:P) :
    ∃v:I,col c (f v)=col c (f u) ∧ low q (f v)=low q (f u) ∧ readout t (f v)=w := by
  obtain ⟨v,x,y,e,d⟩:=h.move u (col q (f u)) (w+t*low p (f u))
  exact ⟨v,x,e,by rw [readout,h.fixed x y e,d,add_sub_cancel_right]⟩

theorem Stage.tall (ne:col c (f i)≠col c (f u)) (l:low p (f i)=low p (f u))
    (x:col c (f j)=col c (f i)) (y:low p (f j)=low p (f i))
    (z:low (c^k) (f j)=low (c^k) (f i)) : col p (f j)=col p (f i) := by
  apply row_inj h.small (Tree.prime q).pos (rigid_prime h.large h.order)
    h.cap h.right h.left (h.size.trans h.order.le) l _ _ y z
  · intro g
    apply ne
    have e:=(ZMod.intCast_eq_intCast_iff _ _ _).mp g
    rw [Nat.cast_mul] at e
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (e.of_mul_left _)
  have cq:=h.left.of_dvd (dvd_mul_right q (q^2)) (dvd_mul_right c (c^k))
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (merge cq
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp (h.read x.symm y).1)
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp x))

#print axioms Stage.tall

end
end Torus.Transversal
