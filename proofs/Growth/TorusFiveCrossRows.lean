import TorusFiveCrossCost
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


theorem Stage.labels (x:C) :
    ∃S:Finset P,S.card=2*q ∧ ∀v∈S,∃j:I,col c (f j)=x ∧ low p (f j)=v := by
  let G:=fun j:portion f x=>f j.val
  let Z:=slice G (0:P) 0
  let L:=fun j:portion f x=>low p (G j)
  have H:=h.board x
  have inj:Set.InjOn L (↑Z) := by
    intro i hi j hj e
    have d:=H.read h.large h.order (i:=i) (j:=j) e
    exact H.unique (t:=0) d.1 d.2
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  refine ⟨Z.image L,(card_image_of_injOn inj).trans (H.size_slice 0 0),?_⟩
  intro v hv
  obtain ⟨j,_,rfl⟩:=mem_image.mp hv
  exact ⟨j.val,part.mp j.property,rfl⟩

theorem Stage.crossed_bound (odd:2<c) (ne:col c (f i)≠col c (f u))
    (l:low q (f i)=low q (f u)) : 4*q≤p+2*(c^k/p) := by
  let _:NeZero c:=⟨h.small.ne_zero⟩
  obtain ⟨S,hs,es,as⟩:=h.private_labels ne l
  obtain ⟨T,ht,et,at'⟩:=h.private_labels ne.symm l.symm
  obtain ⟨x,hx,nx⟩:=exists_mem_notMem_of_card_lt_card
    (show ({col c (f i),col c (f u)}:Finset C).card<(univ:Finset C).card by
      rw [card_univ,ZMod.card];simpa [ne] using odd)
  simp only [mem_insert,mem_singleton,not_or] at nx
  obtain ⟨U,hu,eu⟩:=h.labels x
  have a:Disjoint S T:=by
    apply disjoint_left.mpr
    intro v vs vt
    obtain ⟨j,rfl⟩:=es v vs
    exact ne ((as j vs).symm.trans (at' j vt))
  have b:Disjoint (S∪T) U:=by
    apply disjoint_left.mpr
    intro v val vu
    obtain ⟨j,y,rfl⟩:=eu v vu
    rcases mem_union.mp val with s|t
    · exact nx.1 (y.symm.trans (as j s))
    exact nx.2 (y.symm.trans (at' j t))
  have e:=card_le_univ (S∪T∪U)
  rw [card_union_of_disjoint b,card_union_of_disjoint a,ZMod.card] at e
  omega

#print axioms Stage.crossed_bound

end
end Torus.Transversal
