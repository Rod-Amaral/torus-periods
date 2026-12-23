import TorusFiveUniversalTest
namespace Torus.Mix
variable {A B C D : Type}

def Clear {U V:Type} (i j k:U × V) :=
  i≠j → i≠k → j≠k → i.1≠j.1 ∧ i.1≠k.1 ∧ j.1≠k.1

theorem Clear.turn {i j k:A × B} (h:Clear i j k) : Clear j k i := by
  intro jk ji ki
  obtain ⟨ij,ik,jk'⟩ := h ji.symm ki.symm jk
  exact ⟨jk',ij.symm,ik.symm⟩

abbrev Tile (A B C D:Type) := (A ⊕ B) × C × D

def west (i:Tile A B C D) : (A ⊕ (B × D)) × C :=
  (Sum.elim Sum.inl (fun u => Sum.inr (u,i.2.2)) i.1,i.2.1)

def east (i:Tile A B C D) : ((A × C) ⊕ B) × D :=
  (Sum.elim (fun u => Sum.inl (u,i.2.1)) Sum.inr i.1,i.2.2)

theorem avoid {i j k:Tile A B C D} (W:Clear (west i) (west j) (west k))
    (E:Clear (east i) (east j) (east k)) (ij:i≠j) (ik:i≠k) (jk:j≠k) : i.1≠j.1 := by
  rcases i with ⟨a,x,y⟩
  rcases j with ⟨b,u,v⟩
  rcases k with ⟨c,r,s⟩
  change a ≠ b
  rintro rfl
  cases a <;> cases c <;> simp [west,east,Clear] at * <;> try grind
  obtain ⟨a,b,c⟩ := W (fun e d => ij d e) (fun h e d => ik h d e) (fun h e d => jk h d e)
  exact c (E a b).1 (E a b).2

theorem clear {i j k:Tile A B C D} (W:Clear (west i) (west j) (west k))
    (E:Clear (east i) (east j) (east k)) : Clear i j k := by
  intro ij ik jk
  exact ⟨avoid W E ij ik jk,(avoid W.turn.turn E.turn.turn ik.symm jk.symm ij).symm,
    avoid W.turn E.turn jk ij.symm ik.symm⟩

#print axioms clear
end Torus.Mix
