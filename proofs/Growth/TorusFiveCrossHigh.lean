import TorusFiveCrossStill
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c
theorem row_high (hc:c.Prime) (ha:0<a) (s:Rigid a b p)
    (h:Uniform (a*c*p) (b*c^k*p^2) f) (cp:(a*c*(b*c^k)).Coprime (p*p^2))
    (co:(a*b).Coprime (c*c^k)) (sz:Mirror.Spin.threshold (2*c)≤p)
    (l:low p (f i)=low p (f u)) (ne:col (a*c) (f i)≠col (a*c) (f u))
    (g:col p (f i)=col p (f u)) : high p (f i)=high p (f u) := by
  have v:=(cp.of_dvd_left (show c*c^k∣a*c*(b*c^k) by
    rw [mul_mul_mul_comm];exact dvd_mul_left _ _))
  obtain ⟨A,U⟩:=flow_exists h co v ha hc.pos s i
  obtain ⟨B,V⟩:=flow_exists h co v ha hc.pos s u
  have L:=clear_of U V h cp co l ne
  have E:=coincide hc sz (U.arc h cp) (V.arc h cp) L
    (clear_of V U h cp co l.symm ne.symm)

  have first {j:I} {T:ZMod p→I} (V:Flow (a*c) b p f j T) :
      T (col p (f j))=j :=
    (h.local_stable co v ha hc.pos (Tree.prime p).pos s _ _
      ((ZMod.intCast_eq_intCast_iff _ _ _).mp (V.col_eq _)) (V.mark _)).2 (V.at_r _)
  have t:=congrFun E (col p (f i))
  rwa [curve,curve,first U,g,first V] at t

#print axioms row_high

end
end Torus.Transversal
