import TorusFiveShadeOne
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable (P:Block a b z)
include P


theorem Block.lone
    (y:Active (root 3 (child z l))) (g:Active (root 3 (child z s))) : s=l := by
  have h:Feasible 3 (a+4) (a+b+2+3) z:=by rw [show a+b+2+3=b+5+a by omega];exact P.ok
  by_contra sl
  obtain ⟨i,u⟩:=P.inactive
  have li:l≠i:=by rintro rfl;contradiction
  have si:s≠i:=by rintro rfl;contradiction
  obtain ⟨t,j,jt,e⟩:=(h.restrict l).duplicate (by decide)
  obtain ⟨r,nr,w⟩:=unique_hit (a:=a+2) h (P.live i) P.flat
    u li si sl g jt e
  have:=(P.require y jt e nr (by omega)).1
  omega

theorem Block.sparse :
    ∃i j c:T,∀l t:T,(l,t)≠(i,j)→color z l t=c := by
  have h:Feasible 3 (a+4) (a+b+2+3) z:=by rw [show a+b+2+3=b+5+a by omega];exact P.ok
  obtain ⟨i,f⟩:∃i:T,∀l:T,l≠i→¬Active (root 3 (child z l)):=by
    by_cases v:∃i:T,Active (root 3 (child z i))
    · obtain ⟨i,y⟩:=v
      exact ⟨i,fun l ne g=>ne (P.lone y g)⟩
    exact ⟨0,fun l _ g=>v ⟨l,g⟩⟩
  obtain ⟨t,u,ut,e⟩:=(h.restrict i).duplicate (by decide)
  obtain ⟨j,_,_,w⟩:=unused ut
  refine ⟨i,j,color z i t,?_⟩
  intro l b ne
  by_cases li:l=i
  · subst l
    rcases w b (fun g=>ne (by rw [g])) with rfl|rfl
    · rfl
    exact e
  obtain ⟨s,sl,si⟩:=other (Ne.symm li)
  exact (common_value (a:=a+2) h (P.live l) P.flat
    (f l li) (Ne.symm li) sl si ut e b).symm

#print axioms Block.sparse

end Torus.Pencil.Trio.Deeper
