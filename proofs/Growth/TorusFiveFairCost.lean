import TorusFiveFairLift
namespace Torus.Duplex.Fair
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod 3} {x y:ZMod 2}

abbrev Row (t:ℕ) := Fin t × ZMod 2
def pos (r:Row t) (u:ZMod 3) : Ix t := (r.1,r.2,u)
def Board.e (F:Board a b t) (r:Row t) := F.E (pos r 0)
def Board.Solid (F:Board a b t) (r:Row t) := ∀ u, F.E (pos r u) = F.e r
def Board.pal (F:Board a b t) (r:Row t) := univ.image (fun u => F.S (pos r u))

variable {F:Board a b t} {P Q:Row t} {U V:Finset (ZMod 3)}

theorem small (ne:P≠Q) (hP:F.Solid P) (hQ:F.Solid Q) (eq:F.e P=F.e Q)
    (bP:∀ i ∈ U, ∀ j ∈ U, F.S (pos P i) = F.S (pos P j))
    (bQ:∀ i ∈ V, ∀ j ∈ V, F.S (pos Q i) = F.S (pos Q j)) :
    U.card + V.card ≤ 4 := by
  let G : (↥U ⊕ ↥V) → Ix t := Sum.elim (fun i => pos P i) (fun i => pos Q i)
  have nn : ¬ (P.1=Q.1 ∧ P.2=Q.2) := fun h => ne (Prod.ext h.1 h.2)
  have inj : Function.Injective G := by
    rintro (i|i) (j|j) e <;> simp only [G,Sum.elim_inl,Sum.elim_inr,pos,Prod.mk.injEq] at e
    · exact congrArg Sum.inl (Subtype.ext e.2.2)
    · exact (nn ⟨e.1,e.2.1⟩).elim
    · exact (nn ⟨e.1.symm,e.2.1.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext e.2.2)
  have full (i:↥U ⊕ ↥V) : F.E (G i)=F.e Q := by
    cases i with
    | inl i => exact (hP i).trans eq
    | inr i => exact hQ i
  have good : Cap 3 3 (fun i => F.tiny (G i)) := by
    intro i j k ij ik jk L
    refine forbid (inj.ne ij) (inj.ne ik) (inj.ne jk) ?_ ?_ ((full j).trans (full i).symm)
      ((full k).trans (full i).symm) L
    · cases i <;> cases j <;> cases k <;> simp [G,pos]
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

theorem pal_choose (F:Board a b t) (P:Row t) :
    ∃ U:Finset (ZMod 3), 4 ≤ (F.pal P).card + U.card ∧
      ∀ i ∈ U, ∀ j ∈ U, F.S (pos P i) = F.S (pos P j) := by
  have mem (u) : F.S (pos P u) ∈ F.pal P := mem_image.mpr ⟨u,mem_univ _,rfl⟩
  have one := card_pos.mpr (show (F.pal P).Nonempty from ⟨_,mem 0⟩)
  by_cases sm : (F.pal P).card≤1
  · exact ⟨univ,by rw [card_univ,ZMod.card];omega,fun i _ j _ => card_le_one.mp sm _ (mem i) _ (mem j)⟩
  by_cases big : 3≤(F.pal P).card
  · exact ⟨{0},by simp;omega,by simp⟩
  have no : ¬Set.InjOn (fun u => F.S (pos P u)) ↑(univ:Finset (ZMod 3)) := by
    intro h
    apply big
    rw [Board.pal,card_image_of_injOn h];simp
  unfold Set.InjOn at no
  push Not at no
  obtain ⟨i,_,j,_,e,n⟩ := no
  exact ⟨{i,j},by simp [n];omega,by simp [e]⟩

theorem cost (ne:P≠Q) (hP:F.Solid P) (hQ:F.Solid Q) (eq:F.e P=F.e Q) :
    4 ≤ (F.pal P).card + (F.pal Q).card := by
  obtain ⟨U,hu,h⟩ := pal_choose F P
  obtain ⟨V,hv,g⟩ := pal_choose F Q
  have := small ne hP hQ eq h g
  omega

#print axioms cost
end Torus.Duplex.Fair
