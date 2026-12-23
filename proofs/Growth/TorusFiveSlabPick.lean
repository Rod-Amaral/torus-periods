import TorusFiveSlabInside
namespace Torus.Duplex.Fair
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod 3} {x y:ZMod 2}

variable {F:Board a b t} {P Q:ZMod 3→Fin t} {U V:Finset (ZMod 3)}
variable {r s:Fin t}

def Board.picks (F:Board a b t) (x:ZMod 2) (P:ZMod 3→Fin t):=
    univ.image (fun i=>F.S (P i,x,i))

theorem mixed_small (xy:x≠y)
    (cp:∀u,P u=r ∨ P u=s) (cq:∀u,Q u=r ∨ Q u=s)
    (same:∀u v,F.E (P u,x,u)=F.E (Q v,y,v))
    (bP:∀ i ∈ U, ∀ j ∈ U, F.S (P i,x,i) = F.S (P j,x,j))
    (bQ:∀ i ∈ V, ∀ j ∈ V, F.S (Q i,y,i) = F.S (Q j,y,j)) :
    U.card + V.card ≤ 4 := by
  let G : (↥U ⊕ ↥V) → Ix t := Sum.elim (fun i => (P i,x,i)) (fun i => (Q i,y,i))
  have inj : Function.Injective G := by
    rintro (i|i) (j|j) e <;> simp only [G,Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq] at e
    · exact congrArg Sum.inl (Subtype.ext e.2.2)
    · exact (xy e.2.1).elim
    · exact (xy e.2.1.symm).elim
    · exact congrArg Sum.inr (Subtype.ext e.2.2)
  have both (i:↥U ⊕ ↥V) : (G i).1=r ∨ (G i).1=s:=by
    cases i with
    | inl i=>exact cp i
    | inr i=>exact cq i
  have full (i:↥U ⊕ ↥V) : F.E (G i)=F.E (Q 0,y,0) := by
    cases i with
    | inl i=>exact same _ 0
    | inr i=>exact (same 0 i).symm.trans (same 0 0)
  have good : Cap 3 3 (fun i => F.tiny (G i)) := by
    intro i j k ij ik jk L
    refine forbid (inj.ne ij) (inj.ne ik) (inj.ne jk) ?_ ?_ ((full j).trans (full i).symm)
      ((full k).trans (full i).symm) L
    · rcases both i with a|a <;> rcases both j with b|b <;> rcases both k with c|c <;>
        simp only [a,b,c] <;> tauto
    rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k
    · exact twin (bP _ i.property _ j.property)
    · exact twin (bP _ i.property _ j.property)
    · exact turned (bP _ i.property _ k.property)
    · exact double_end (bQ _ j.property _ k.property)
    · exact double_end (bP _ j.property _ k.property)
    · exact turned (bQ _ i.property _ k.property)
    · exact twin (bQ _ i.property _ j.property)
    · exact twin (bQ _ i.property _ j.property)
  simpa using at_most_four _ good

theorem pick_choose (F:Board a b t) (x:ZMod 2) (P:ZMod 3→Fin t) :
    ∃ U:Finset (ZMod 3), 4 ≤ (F.picks x P).card + U.card ∧
      ∀ i ∈ U, ∀ j ∈ U, F.S (P i,x,i) = F.S (P j,x,j) := by
  have mem (u) : F.S (P u,x,u) ∈ F.picks x P := mem_image.mpr ⟨u,mem_univ _,rfl⟩
  have one := card_pos.mpr (show (F.picks x P).Nonempty from ⟨_,mem 0⟩)
  by_cases sm : (F.picks x P).card≤1
  · exact ⟨univ,by rw [card_univ,ZMod.card];omega,fun i _ j _ => card_le_one.mp sm _ (mem i) _ (mem j)⟩
  by_cases big : 3≤(F.picks x P).card
  · exact ⟨{0},by simp;omega,by simp⟩
  have no : ¬Set.InjOn (fun u => F.S (P u,x,u)) ↑(univ:Finset (ZMod 3)) := by
    intro h
    apply big
    rw [Board.picks,card_image_of_injOn h];simp
  unfold Set.InjOn at no
  push Not at no
  obtain ⟨i,_,j,_,e,n⟩ := no
  exact ⟨{i,j},by simp [n];omega,by simp [e]⟩


theorem picked_cost (xy:x≠y)
    (cp:∀u,P u=r ∨ P u=s) (cq:∀u,Q u=r ∨ Q u=s)
    (same:∀u v,F.E (P u,x,u)=F.E (Q v,y,v)):
    4≤(F.picks x P).card+(F.picks y Q).card:=by
  obtain ⟨U,hu,h⟩:=pick_choose F x P
  obtain ⟨V,hv,g⟩:=pick_choose F y Q
  have:=mixed_small xy cp cq same h g
  omega

#print axioms picked_cost
end Torus.Duplex.Fair
