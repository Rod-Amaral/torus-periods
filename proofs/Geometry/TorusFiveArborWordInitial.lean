import TorusFiveArborWordAvoid
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

theorem first (H:∀v i,Axis v i → mass A≤mass (Sums.pack A v i)):
    start p k A.card⊆A:=by
  intro y Y
  have K:=mem_start.mp Y
  by_contra V
  have U:A.image number⊆range (number y):=by
    intro n N
    obtain ⟨x,X,rfl⟩:=mem_image.mp N
    rw [mem_range]
    rcases lt_trichotomy (number x) (number y) with Q|Q|Q
    · exact Q
    · exact False.elim (V (unique Q ▸ X))
    obtain ⟨v,i,D,L⟩:=reduce X V Q
    exact False.elim (L.not_ge (H v i D))
  have L:=card_le_card U
  rw [card_range,card_image_of_injective _ unique] at L
  exact K.not_ge L

theorem Avoid.initial (P:Avoid A B C):
    Avoid (start p k A.card) (start p k B.card) (start p k C.card):=by
  suffices T:∀n,∀A B C:Finset (Word p k),Avoid A B C → mass A+mass B+mass C=n →
      Avoid (start p k A.card) (start p k B.card) (start p k C.card) from T _ _ _ _ P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    intro A B C J N
    by_cases Q:∃v i,Axis (p:=p) (k:=k) v i ∧
        mass (Sums.pack A v i)+mass (Sums.pack B v i)+mass (Sums.pack C v i)<n
    · obtain ⟨v,i,D,L⟩:=Q
      have K:=ih _ L _ _ _ (J.pack D) rfl
      rwa [D.card,D.card,D.card] at K
    push Not at Q
    intro x X y Y z Z
    apply J x _ y _ z _
    · apply first _ X
      intro v i D
      have:=Q v i D
      have:=D.mass B
      have:=D.mass C
      omega
    · apply first _ Y
      intro v i D
      have:=Q v i D
      have:=D.mass A
      have:=D.mass C
      omega
    apply first _ Z
    intro v i D
    have:=Q v i D
    have:=D.mass A
    have:=D.mass B
    omega

#print axioms Avoid.initial

end Torus.Compression.Sums
