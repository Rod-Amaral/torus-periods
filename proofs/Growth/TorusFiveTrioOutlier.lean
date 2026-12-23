import TorusFiveTrioLone
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem other (li:l≠i) : ∃s:T,s≠i ∧ s≠l := by
  revert i l
  decide

theorem unused (ut:u≠t) : ∃j:T,j≠t ∧ j≠u ∧ ∀b:T,b≠j→b=t ∨ b=u := by
  revert t u
  decide

theorem one_exception (h:Feasible 3 4 9 z) (flat:¬Active (root 3 z)) :
    ∃i j c:T,∀l t:T,(l,t)≠(i,j)→color z l t=c := by
  obtain ⟨i,f⟩:∃i:T,∀l:T,l≠i→¬Active (root 3 (child z l)):=by
    by_cases v:∃i:T,Active (root 3 (child z i))
    · obtain ⟨i,y⟩:=v
      exact ⟨i,fun l ne g=>ne (lone h flat y g)⟩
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
  exact (common_value (a:=2) h (by decide) (by rw [three_cost]) flat
    (f l li) (Ne.symm li) sl si ut e b).symm

theorem residues (h:Feasible 3 4 9 z) (flat:¬Active (root 3 z)) :
    ∃i j:T,∃v:ℤ,∀l t:T,(l,t)≠(i,j)→∀x:ℕ,z (put l (put t x))≡v [ZMOD 9] := by
  obtain ⟨i,j,c,m⟩:=one_exception h flat
  refine ⟨i,j,(root 3 z 0).val+3*(c.val:ℤ),?_⟩
  intro l t ne x
  have E:root 3 z l=root 3 z 0:=Classical.byContradiction fun g=>flat ⟨l,0,g⟩
  have w:child z l (put t x)≡c.val [ZMOD (3:ℕ)] := by
    rw [←ZMod.intCast_eq_intCast_iff,residue (Lip.sub h.lip l),Int.cast_natCast,
      ZMod.natCast_zmod_val]
    exact m l t ne
  rw [digit_div h.lip l,E]
  exact ((Int.ModEq.mul_left' (c:=(3:ℤ)) w).add_left _)

#print axioms one_exception
#print axioms residues

end Torus.Pencil.Trio
