import TorusFiveCrossCut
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


theorem Stage.two_colors (x:col 3 (f j)=col 3 (f i)) (y:col 3 (f u)=col 3 (f i))
    (d:low q (f i)≠low q (f j)) (v:low q (f u)≠low q (f i))
    (w:low q (f u)≠low q (f j)) : False := by
  let L:=portion f (col 3 (f i))
  let G:=fun j:L=>f j.val
  have g (t:I) (e:col 3 (f t)=col 3 (f i)) :
      ∃a:L,col q (G a)=0 ∧ col p (G a)=0 ∧ low q (G a)=low q (f t):=by
    obtain ⟨r,z,b,c,D⟩:=h.move t 0 0
    exact ⟨⟨r,part.mpr (z.trans e)⟩,b,D,c⟩
  obtain ⟨a,aq,ap,al⟩:=g i rfl
  obtain ⟨b,bq,bp,bl⟩:=g j x
  obtain ⟨c,cq,cp,cl⟩:=g u y
  have ij:a≠b:=fun e=>d (by rw [←al,←bl,e])
  have iu:a≠c:=fun e=>v (by rw [←al,←cl,e])
  have ju:b≠c:=fun e=>w (by rw [←bl,←cl,e])
  exact (h.board (col 3 (f i))).avoid a b c ij iu ju
    (fixed_col (bq.trans aq.symm) (cq.trans aq.symm))
    (fixed_col (bp.trans ap.symm) (cp.trans ap.symm))

theorem Stage.row_color (short:Short) (near:p≤3*q) (cheap:3^(k+1)<3*p)
    (x:col 3 (f j)=col 3 (f i)) (v:low 3 (f j)=low 3 (f i)) :
    low q (f j)=low q (f i) := by
  by_contra g
  apply h.varies near cheap
  have L (b:I):low 3 (f b)=low 3 (f i):=by
    obtain ⟨u,y,z,_⟩:=h.reach b (col 3 (f i)) 0
    by_cases m:low q (f u)=low q (f i)
    · exact z.symm.trans (h.still (by decide) short m)
    by_cases n:low q (f u)=low q (f j)
    · exact z.symm.trans ((h.still (by decide) short n).trans v)
    exact (h.two_colors x y (Ne.symm g) m n).elim
  exact fun a b=>(L a).trans (L b).symm

#print axioms Stage.row_color

end
end Torus.Transversal
