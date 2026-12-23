import TorusFiveTwinGridTransport
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {u v w d e f:U} {B:Plate m} {A:Plate 19} {c:F}

structure Match (A:Plate 19) (B:Plate m) (c:F) where
  map : Fin m→J
  inj : Function.Injective map
  onto : ∀j:J,(A.top j).2=c→∃i,map i=j
  top : ∀i,A.top (map i)=((B.top i).1,c)
  mark : ∀i,A.mark (map i)=((B.mark i).1,(B.top i).2)
  bit : ∀i,(A.bit (map i)).2=(B.mark i).2

theorem Sample.matching (V:Sample) {D:Field} (p:D.z=(fun i=>xy 16 (V.point i))) (h:A.z=D.z)
    (c:F) : ∃B:Plate (V.len c),Short B ∧ Nonempty (Match A B c):=by
  obtain ⟨B,hB,e⟩:=V.make_short p c
  refine ⟨B,hB,⟨⟨V.pick c,V.injective c,?_,?_,?_,?_⟩⟩⟩
  · intro j g
    simp only [Plate.top,h,p,V.orig] at g
    exact V.onto c j g
  · intro i
    simp only [Plate.top,h,p,V.xy_pick,e,oned]
  · intro i
    simp only [Plate.top,Plate.mark,h,p,V.xy_pick,e,twod]
  intro i
  simp only [Plate.bit,Plate.mark,h,p,V.xy_pick,e,threed]

def base (c:F) (u:U):U:=(u.1,c)
def label (u v:U):U:=(v.1,u.2)

theorem choicesX (u v:U) : v.1=u.1 ↔ v=u ∨ v=u+X:=
  (by decide +kernel:∀u v:U,v.1=u.1 ↔ v=u ∨ v=u+X) u v

variable (M:Match A B c)

include M in
theorem Match.n (u:U) : A.n (base c u)=B.n u+B.n (u+X):=by
  have E:Disjoint (B.suit u) (B.suit (u+X)):=by
    simp only [disjoint_left,Plate.suit,mem_filter,mem_univ,true_and]
    intro i hi hj
    exact cd (by decide:X≠0) u (hj.symm.trans hi)
  unfold Plate.n
  rw [←card_union_of_disjoint E]
  symm
  apply card_bij (fun i _=>M.map i)
  · intro i hi
    simp only [mem_union,Plate.suit,mem_filter,mem_univ,true_and] at hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [M.top];exact Prod.ext ((choicesX u (B.top i)).mpr hi) rfl
  · intro i _ j _;exact fun h=>M.inj h
  · intro j hj
    have H:A.top j=base c u:=(mem_filter.mp hj).2
    obtain ⟨i,rfl⟩:=M.onto j (congrArg Prod.snd H)
    rw [M.top] at H
    exact ⟨i,by simpa only [mem_union,Plate.suit,mem_filter,mem_univ,true_and] using
      (choicesX u (B.top i)).mp (Prod.mk.inj H).1,rfl⟩

theorem Match.cell (i:Fin m) (u v:U) :
    M.map i ∈ A.cell (base c u) (label u v) ↔ i∈B.cell u v ∨ i∈B.cell u (v+X):=by
  simp only [A.mem,B.mem,M.top,M.mark,base,label,Prod.mk.injEq,and_true]
  rw [←and_or_left,←choicesX]
  exact ⟨fun h=>⟨Prod.ext h.1 h.2.2,h.2.1⟩,fun h=>⟨congrArg Prod.fst h.1,h.2,congrArg Prod.snd h.1⟩⟩

include M in
theorem Match.cnt (u v:U) : A.cnt (base c u) (label u v)=B.cnt u v+B.cnt u (v+X):=by
  have E:Disjoint (B.cell u v) (B.cell u (v+X)):=by
    apply disjoint_left.mpr
    intro i hi hj
    exact cd (by decide:X≠0) v (((B.mem _ _ _).mp hj).2.symm.trans ((B.mem _ _ _).mp hi).2)
  unfold Plate.cnt
  rw [←card_union_of_disjoint E]
  symm
  apply card_bij (fun i _=>M.map i)
  · intro i hi;exact (M.cell i u v).mpr (mem_union.mp hi)
  · intro i _ j _;exact fun h=>M.inj h
  intro j hj
  have H:=((A.mem _ _ _).mp hj).1
  obtain ⟨i,rfl⟩:=M.onto j (congrArg Prod.snd H)
  exact ⟨i,mem_union.mpr ((M.cell i u v).mp hj),rfl⟩

#print axioms Match.cnt

end Torus.Weave
