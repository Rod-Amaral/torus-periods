import TorusFiveTrioSpot
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem wide_lone (h:Feasible 3 (a+4) (2*(a+4)+1) z) (flat:¬Active (root 3 z))
    (y:Active (root 3 (child z l))) (g:Active (root 3 (child z s))) : s=l := by
  by_contra sl
  obtain ⟨i,u⟩:=not_forall.mp (wide_not_all (a:=a) (by rwa [show 2*a+9=2*(a+4)+1 by omega]) flat)
  have li:l≠i:=by rintro rfl;contradiction
  have si:s≠i:=by rintro rfl;contradiction
  obtain ⟨t,j,jt,e⟩:=(h.restrict l).duplicate (by decide)
  obtain ⟨r,nr,w⟩:=unique_hit (a:=a+2) h (by omega) (odd_index (by omega) (by decide)) flat
    u li si sl g jt e
  exact wide_no_one (a:=a) (by rwa [show 2*a+9=2*(a+4)+1 by omega]) flat y jt e nr w

theorem wide_one_exception (h:Feasible 3 (a+4) (2*(a+4)+1) z) (flat:¬Active (root 3 z)) :
    ∃i j c:T,∀l t:T,(l,t)≠(i,j)→color z l t=c := by
  obtain ⟨i,f⟩:∃i:T,∀l:T,l≠i→¬Active (root 3 (child z l)):=by
    by_cases v:∃i:T,Active (root 3 (child z i))
    · obtain ⟨i,y⟩:=v
      exact ⟨i,fun l ne g=>ne (wide_lone h flat y g)⟩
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
  exact (common_value (a:=a+2) h (by omega) (odd_index (by omega) (by decide)) flat
    (f l li) (Ne.symm li) sl si ut e b).symm

theorem wide_residues (h:Feasible 3 (a+4) (2*(a+4)+1) z) (flat:¬Active (root 3 z)) :
    ∃i j:T,∃v:ℤ,∀l t:T,(l,t)≠(i,j)→∀x:ℕ,z (put l (put t x))≡v [ZMOD 9] := by
  obtain ⟨i,j,c,m⟩:=wide_one_exception h flat
  refine ⟨i,j,(root 3 z 0).val+3*(c.val:ℤ),?_⟩
  intro l t ne x
  have E:root 3 z l=root 3 z 0:=Classical.byContradiction fun g=>flat ⟨l,0,g⟩
  have w:child z l (put t x)≡c.val [ZMOD (3:ℕ)] := by
    rw [←ZMod.intCast_eq_intCast_iff,residue (Lip.sub h.lip l),Int.cast_natCast,
      ZMod.natCast_zmod_val]
    exact m l t ne
  rw [digit_div h.lip l,E]
  exact ((Int.ModEq.mul_left' (c:=(3:ℤ)) w).add_left _)

#print axioms wide_residues
end Torus.Pencil.Trio
