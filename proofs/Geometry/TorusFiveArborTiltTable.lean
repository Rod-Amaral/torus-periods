import TorusFiveArborTiltSwap
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

/-- Enumerate the layers in the partition. -/
theorem Partition.enumerate (H:Partition p a f k V):
    ∃ G:Fin k→ℤ→ι,(∀i,Layer p a f V (G i)) ∧ ∀i j x y,G i x=G j y → i=j:=by
  induction H with
  | empty=>exact ⟨Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | @add k V g L _ ih=>
    obtain ⟨F,E,N⟩:=ih
    have away (i:Fin k) (x y:ℤ):g x≠F i y:=by
      intro e
      exact (mem_sdiff.mp ((E i).mem y)).2 (mem_filter.mpr
        ⟨(mem_sdiff.mp ((E i).mem y)).1,x,e⟩)
    let G:Fin (k+1)→ℤ→ι:=Fin.cases g F
    refine ⟨G,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero=>exact L
      | succ i=>
        exact ⟨fun x=>(mem_sdiff.mp ((E i).mem x)).1,(E i).col,(E i).periodic,(E i).strict⟩
    intro i j x y e
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (away _ _ _ e).elim
    · exact (away _ _ _ e.symm).elim
    · exact congrArg Fin.succ (N _ _ x y e)

/-- Re-index by a layer and a column. -/
theorem Partition.table (H:Partition p a f k V):
    ∃ e:Fin k × Fin (p^a)→ι, Function.Injective e ∧ (∀i,e i∈V) ∧
      (∀i x,(f (e (i,x))).1 ≡ (x.val:ℤ) [ZMOD (p:ℤ)^a]) ∧
      ∀i x y,∀d<a, (x.val:ℤ) ≡ (y.val:ℤ) [ZMOD (p:ℤ)^d] →
        (f (e (i,x))).2 ≡ (f (e (i,y))).2 [ZMOD (p:ℤ)^(d+1)]:=by
  obtain ⟨G,E,N⟩:=H.enumerate
  refine ⟨fun w=>G w.1 w.2.val,?_,fun i=>(E i.1).mem _,fun i x=>(E i).col _,
    fun i x y d h e=>(E i).strict d h _ _ e⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  change G i x.val=G j y.val at e
  have C: (x.val:ℤ) ≡ (y.val:ℤ) [ZMOD (p:ℤ)^a]:=by
    apply ((E i).col _).symm.trans
    rw [e]
    exact (E j).col _
  rw [←Nat.cast_pow] at C
  have D:=Fin.ext ((Int.natCast_modEq_iff.mp C).eq_of_lt_of_lt x.isLt y.isLt)
  exact Prod.ext (N _ _ _ _ e) D

#print axioms Partition.table

end Torus.Projection
