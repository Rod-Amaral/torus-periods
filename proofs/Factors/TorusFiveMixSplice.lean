import TorusFiveMixTile
namespace Torus.Mix
open Ovals
variable {A B C D : Type} {m n t r s:ℕ}

def Represents (m n:ℕ) (f:A × B → Point) :=
  ∀ i j k, Line m n (f i) (f j) (f k) → Clear i j k

theorem Represents.change {f:A × B → Point} (h:Represents m n f)
    (u:C ≃ A) (v:D ≃ B) : Represents m n (f ∘ (u.prodCongr v)) := by
  intro i j k L ij ik jk
  let e := u.prodCongr v
  obtain ⟨x,y,z⟩ := h (e i) (e j) (e k) L
    (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
  exact ⟨fun d => x (congrArg u d),fun d => y (congrArg u d),fun d => z (congrArg u d)⟩

theorem label_iff [Fintype A] [Fintype B] (u:Fintype.card A=t)
    (v:Fintype.card B=m) : Labels m n t ↔ ∃ f:A × B → Point, Represents m n f := by
  let a := Fintype.equivFinOfCardEq u
  let b := Fintype.equivFinOfCardEq v
  constructor
  · rintro ⟨f,h⟩
    have H:Represents m n f := fun i j k L ij ik jk => h i j k ij ik jk L
    exact ⟨_,H.change a b⟩
  rintro ⟨f,h⟩
  have H := h.change a.symm b.symm
  exact ⟨_,fun i j k ij ik jk L => H i j k L ij ik jk⟩

theorem splice (co:(m*n).Coprime (r*s))
    {f:(A ⊕ (B × D)) × C → Point} {g:((A × C) ⊕ B) × D → Point}
    (W:Represents m n f) (E:Represents r s g) :
    ∃ F:Tile A B C D → Point, Represents (m*r) (n*s) F := by
  have lift (i:Tile A B C D) := glue co (f (west i)) (g (east i))
  refine ⟨fun i => Classical.choose (lift i),?_⟩
  intro i j k L
  obtain ⟨ia,ib,ic,id⟩ := Classical.choose_spec (lift i)
  obtain ⟨ja,jb,jc,jd⟩ := Classical.choose_spec (lift j)
  obtain ⟨ka,kb,kc,kd⟩ := Classical.choose_spec (lift k)
  obtain ⟨L₁,L₂⟩ := (split co _ _ _).mp L
  exact clear (W _ _ _ (line_congr ia ib ja jb ka kb L₁)) (E _ _ _ (line_congr ic id jc jd kc kd L₂))

theorem mix {u v:ℕ} (co:(m*n).Coprime (r*s))
    (W:Labels m n (u+v*r)) (E:Labels r s (u*m+v)) :
    Labels (m*r) (n*s) (u+v) := by
  obtain ⟨_,h⟩ := (label_iff (A:=Fin u ⊕ Fin v × Fin r) (B:=Fin m) (by simp) (by simp)).mp W
  obtain ⟨_,g⟩ := (label_iff (A:=(Fin u × Fin m) ⊕ Fin v) (B:=Fin r) (by simp) (by simp)).mp E
  exact (label_iff (A:=Fin u ⊕ Fin v) (B:=Fin m × Fin r) (by simp) (by simp)).mpr (splice co h g)

#print axioms mix
end Torus.Mix
