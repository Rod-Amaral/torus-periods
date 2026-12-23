import TorusFiveCrossTint
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c

local notation "T" => ZMod 3
local notation "Short" => p+2*(3^(k+2)/p)<4*q
variable {F G H:ZMod p→I} {t:ZMod q}

variable (h:Stage 3 (k+2) q p f)
include h


theorem Stage.bridge_color (short:Short) (ij:col 3 (f i)≠col 3 (f j))
    (l:low p (f i)=low p (f j)) (e:readout t (f j)=readout t (f i)) :
    low 3 (f j)=low 3 (f i) := by
  obtain ⟨F,a⟩:=h.rail i t
  obtain ⟨G,b⟩:=h.rail j t
  have diff (x y:P):col 3 (f (F x))≠col 3 (f (G y)):=by rw [a.x,b.x];exact ij
  have mp (x:P):low p (f (F x))=low p (f (G x)):=by rw [a.y,b.y,l]
  have pos (x:P):col p (f (F x))=col p (f (G x)):=by rw [a.pos,b.pos]
  have top (x:P):=h.pair_top (diff x x) (mp x) (pos x)
  have L:¬Line 3 (3^(k+2)) (f (F 0)) (f (F 1)) (f (G 0)) := by
    apply h.line (i:=F 0) (j:=F 1) (u:=G 0) t ((a.qloc 1).trans (a.qloc 0).symm)
      ((b.qloc 0).trans (e.trans (a.qloc 0).symm))
      (fun r=>(zero_ne_one:(0:P)≠1) (by rw [←a.pos 0,←a.pos 1,r]))
      (fun r=>diff 0 0 (by rw [r])) (fun r=>diff 1 0 (by rw [r]))
    apply Chord.lift ((a.y 1).trans (a.y 0).symm) (mp 0).symm
    rw [←pos 0,←top 0]
    simp [det]
  have A:=(h.dense short a ij l).1
  have B:=(h.dense short b ij.symm l.symm).1
  have r:=(ZMod.intCast_eq_intCast_iff _ _ 3).mp ((A 1).trans (A 0).symm)
  have g:=(slope_step h.small ((a.x 0).trans (a.x 1).symm) L (j:=1) (by rw [pow_one];exact r)).2
  rw [pow_one] at g
  exact (B 0).symm.trans (((ZMod.intCast_eq_intCast_iff _ _ 3).mpr g).trans (A 0))

#print axioms Stage.bridge_color

end
end Torus.Transversal
