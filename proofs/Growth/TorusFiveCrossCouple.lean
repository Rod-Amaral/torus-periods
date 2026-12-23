import TorusFiveCrossFile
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


theorem Stage.coupled (a:Rail p f i F t) (b:Rail p f j G t) (d:Rail p f u H t)
    (ij:col 3 (f i)≠col 3 (f j)) (iu:col 3 (f i)≠col 3 (f u))
    (ju:col 3 (f j)≠col 3 (f u)) (l:low p (f i)=low p (f j))
    (e:readout t (f j)=readout t (f i)) (g:readout t (f u)=readout t (f i)) :
    Coupled k (f ∘ F) (f ∘ G) (f ∘ H) := by
  have diff (x y:P):col 3 (f (F x))≠col 3 (f (G y)):=by rw [a.x,b.x];exact ij
  have mp (x:P):low p (f (F x))=low p (f (G x)):=by rw [a.y,b.y,l]
  have pos (x:P):col p (f (F x))=col p (f (G x)):=by rw [a.pos,b.pos]
  have top (x:P):=h.pair_top (diff x x) (mp x) (pos x)
  refine ⟨fun x y=>(a.x x).trans (a.x y).symm,fun x y=>(d.x x).trans (d.x y).symm,
    fun x=>(diff x x).symm,?_,?_⟩
  · intro x y ne
    apply h.line (i:=F x) (j:=F y) (u:=G x) t ((a.qloc y).trans (a.qloc x).symm)
      ((b.qloc x).trans (e.trans (a.qloc x).symm))
      (fun r=>ne (by rw [←a.pos x,←a.pos y,r]))
      (fun r=>diff x x (by rw [r])) (fun r=>diff y x (by rw [r]))
    apply Chord.lift ((a.y y).trans (a.y x).symm) (mp x).symm
    rw [←pos x,←top x]
    simp [det]
  intro x y
  have m:F x≠H y:=by
    intro w
    exact iu (by rw [←a.x x,←d.x y,w])
  have n:G x≠H y:=by
    intro w
    exact ju (by rw [←b.x x,←d.x y,w])
  exact h.line (i:=F x) (j:=G x) (u:=H y) t
    ((b.qloc x).trans (e.trans (a.qloc x).symm))
    ((d.qloc y).trans (g.trans (a.qloc x).symm)) (fun r=>diff x x (by rw [r])) m n
    (same_line (pos x) (digits (mp x) (top x)))

theorem Stage.exclusive (short:Short) (high:7*3^k<3*p)
    (ij:col 3 (f i)≠col 3 (f j)) (iu:col 3 (f i)≠col 3 (f u))
    (ju:col 3 (f j)≠col 3 (f u)) (l:low p (f i)=low p (f j))
    (e:readout t (f j)=readout t (f i)) (g:readout t (f u)=readout t (f i))
    (s:low 3 (f u)=low 3 (f i)) :
    ∀v:I,low p (f v)=low p (f u)→col 3 (f v)=col 3 (f u) := by
  intro v m
  by_contra n
  obtain ⟨F,a⟩:=h.rail i t
  obtain ⟨G,b⟩:=h.rail j t
  obtain ⟨H,d⟩:=h.rail u t
  have A:=h.dense short a ij l
  have B:=h.dense short d (Ne.symm n) m.symm
  rw [s] at B
  have V:=(h.coupled a b d ij iu ju l e g).bound A B
  rw [ZMod.card] at V
  exact high.not_ge V

#print axioms Stage.exclusive

end
end Torus.Transversal
