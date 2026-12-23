import TorusFiveTwinAction
namespace Torus.Mirror
open Finset
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable (S : Scene q p)

include S in
theorem Scene.impossible : False := by
  have large := S.big
  have t := S.twin
  have two := RowGraph.two_ne (p:=p) (by omega)
  have th := three_ne (p:=p) (by omega)
  have four : (4:P)≠0 := by rw [show (4:P)=(2:P)^2 by ring];exact pow_ne_zero 2 two
  obtain ⟨i,a,b,h₁,u⟩ := S.action 2 two (fun e => one_ne_zero (show (1:P)=0 by linear_combination e))
  obtain ⟨j,c,d,h₂,v⟩ := S.action 4 four (fun e => th (by linear_combination e))
  exact no_action (by omega) (by omega) S.g S.inj (fun x => (S.ok x).2) h₁ h₂ u v

#print axioms Scene.impossible
end Torus.Mirror

namespace Torus.Strips
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}

theorem Grid.no_twin (h : Grid q p f) (large : 43≤q) (twin : p=q+2) : False := by
  rcases h.choice (by omega) (by omega) with w|w
  · obtain ⟨T⟩ := h.sheet w
    exact T.impossible h large twin
  obtain ⟨U⟩ := h.swap.sheet w
  let T : Twin q p f := ⟨h,large,twin,U⟩
  obtain ⟨F⟩ := T.frame
  obtain ⟨s⟩ := F.scene
  exact s.impossible

#print axioms Grid.no_twin
end Torus.Strips
