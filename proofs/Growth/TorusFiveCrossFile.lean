import TorusFiveCrossSection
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

structure Rail (p:ℕ) (f:I→Point) (i:I) (F:ZMod p→I) (t:Q) : Prop where
  x : ∀u,col 3 (f (F u))=col 3 (f i)
  qloc : ∀u,readout t (f (F u))=readout t (f i)
  y : ∀u,low p (f (F u))=low p (f i)
  pos : ∀u,col p (f (F u))=u

variable (h:Stage 3 (k+2) q p f)
include h

theorem Stage.rail (i:I) (t:Q) : ∃F:P→I,Rail p f i F t := by
  choose F a b d r using h.move i (col q (f i))
  exact ⟨F,a,fun u=>by rw [readout,readout,b,d],fun u=>h.fixed (a u) (b u) (d u),r⟩

theorem Stage.dense (short:Short) (g:Rail p f i F t)
    (ne:col 3 (f i)≠col 3 (f j)) (l:low p (f i)=low p (f j)) :
    DenseRow k (low 3 (f i)) (f ∘ F) := by
  refine ⟨fun v=>h.still_p (by decide) short (g.x v) (g.y v),?_⟩
  intro u v e
  have b:=h.tall (i:=F v) (j:=F u) (u:=j) (fun d=>ne ((g.x v).symm.trans d))
    ((g.y v).trans l) ((g.x u).trans (g.x v).symm) ((g.y u).trans (g.y v).symm) e
  exact (g.pos u).symm.trans (b.trans (g.pos v))

#print axioms Stage.dense

end
end Torus.Transversal
