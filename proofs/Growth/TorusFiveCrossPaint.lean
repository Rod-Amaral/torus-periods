import TorusFiveCrossSets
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

def side (q:ℕ) (f:I→Point) (i j u:I) (L:ZMod p) : Prop :=
  ∃z:I,col 3 (f z)=col 3 (f u) ∧ low q (f z)=low q (f u) ∧ low p (f z)=L ∧
    ∃t:ZMod q,readout t (f j)=readout t (f i) ∧ readout t (f z)=readout t (f i)

def painted (q:ℕ) (f:I→Point) (m:ZMod p) (L:ZMod p × ZMod p × ZMod p) : Prop :=
  ∃i j u:I,col 3 (f i)=0 ∧ col 3 (f j)=1 ∧ col 3 (f u)=2 ∧
    low p (f i)=m ∧ low p (f j)=m ∧ low p (f u)=m ∧
    side q f j u i L.1 ∧ side q f u i j L.2.1 ∧ side q f i j u L.2.2

variable (h:Stage 3 (k+2) q p f)
include h

theorem Stage.get_side (short:Short) (near:p≤3*q) (cheap:3^(k+1)<3*p) (high:7*3^k<3*p)
    (ij:col 3 (f i)≠col 3 (f j)) (iu:col 3 (f i)≠col 3 (f u))
    (ju:col 3 (f j)≠col 3 (f u))
    (l:low p (f i)=low p (f j)) (r:low p (f i)=low p (f u)) :
    ∃L ∈ uniqueTo p f (col 3 (f u)), side q f i j u L := by
  obtain ⟨z,e,v,d,t,tj,tz⟩:=h.outside short high ij l _ iu ju
  obtain ⟨_,_,_,_,s,us,_⟩:=h.outside short high iu r _ ij ju.symm
  have E:=h.bridge_color short iu r us
  exact ⟨low p (f z),mem_filter.mpr ⟨roster_iff.mpr ⟨z,e,rfl⟩,d⟩,
    z,e,h.row_color short near cheap e (v.trans E.symm),rfl,t,tj,tz⟩

theorem Stage.paint (short:Short) (near:p≤3*q) (cheap:3^(k+1)<3*p) (high:7*3^k<3*p)
    {m:P} (e:m ∈ sharedByAll p f) :
    ∃L ∈ uniqueTo p f 0 ×ˢ (uniqueTo p f 1 ×ˢ uniqueTo p f 2), painted q f m L := by
  obtain ⟨e0,f12⟩:=mem_inter.mp e
  obtain ⟨e1,e2⟩:=mem_inter.mp f12
  obtain ⟨i,X,x⟩:=roster_iff.mp e0
  obtain ⟨j,Y,y⟩:=roster_iff.mp e1
  obtain ⟨u,Z,z⟩:=roster_iff.mp e2
  have ij:col 3 (f i)≠col 3 (f j):=by rw [X,Y];decide
  have iu:col 3 (f i)≠col 3 (f u):=by rw [X,Z];decide
  have ju:col 3 (f j)≠col 3 (f u):=by rw [Y,Z];decide
  obtain ⟨a,A,l⟩:=h.get_side short near cheap high ju ij.symm iu.symm (y.trans z.symm) (y.trans x.symm)
  obtain ⟨b,B,r⟩:=h.get_side short near cheap high iu.symm ju.symm ij (z.trans x.symm) (z.trans y.symm)
  obtain ⟨c,D,s⟩:=h.get_side short near cheap high ij iu ju (x.trans y.symm) (x.trans z.symm)
  rw [X] at A
  rw [Y] at B
  rw [Z] at D
  exact ⟨(a,b,c),mem_product.mpr ⟨A,mem_product.mpr ⟨B,D⟩⟩,i,j,u,X,Y,Z,x,y,z,l,r,s⟩

#print axioms Stage.paint

end
end Torus.Transversal
