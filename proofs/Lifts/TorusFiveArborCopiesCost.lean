import TorusFiveArborCopiesCurve
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

omit [Fact p.Prime] in
theorem Scene.charge_set (H:Scene p n f V W) (N:0<n) (F:U⊆V)
    (D:Disjoint (common p f V W) U) (E:Set.InjOn (color n f) U):
    (common p f V W).card+U.card≤n:=by
  let _:NeZero n:=⟨N.ne'⟩
  have B:common p f V W⊆V:=filter_subset _ _
  have K:Set.InjOn (color n f) ↑(common p f V W∪U):=by
    intro i I j J Z
    rcases mem_union.mp I with I|I <;>rcases mem_union.mp J with J|J
    · exact H.reserved I (B J) Z
    · exact H.reserved I (F J) Z
    · exact (H.reserved J (F I) Z.symm).symm
    exact E I J Z
  rw [←card_union_of_disjoint D,←card_image_of_injOn K]
  exact (card_le_univ _).trans_eq (ZMod.card _)

theorem Scene.cost (H:Scene p n f V W) (N:0<n) (T:Triangles p)
    (L:Curve f V z A) (R:Curve f W z B) (E:A u=B u) (D:A≠B):
    (common p f V W).card+3≤n:=by
  obtain ⟨x,y,t,X,Y,Z⟩:=triangles T L.poly R.poly E D
  obtain ⟨i,I,M⟩:=L.get x
  obtain ⟨j,J,Q⟩:=L.get y
  obtain ⟨l,K,P⟩:=L.get t
  have U:=H.forces R M Q I J X
  have V₁:=H.forces R Q P J K Y
  have W₁:=H.forces R P M K I Z
  have F:({i,j,l}:Finset ι).card=3:=card_triple_eq_three_iff.mpr
    ⟨fun C=>U (congrArg _ C),fun C=>W₁ (congrArg _ C.symm),fun C=>V₁ (congrArg _ C)⟩
  rw [←F]
  apply H.charge_set N
  · intro o O
    simp only [mem_insert,mem_singleton] at O
    rcases O with rfl|rfl|rfl <;>assumption
  · apply disjoint_left.mpr
    intro o O G
    simp only [mem_insert,mem_singleton] at G
    rcases G with rfl|rfl|rfl
    · exact private_slot R M X.2.1 O
    · exact private_slot R Q Y.2.1 O
    exact private_slot R P Z.2.1 O
  intro o O l L₀ E₀
  simp only [Finset.mem_coe,mem_insert,mem_singleton] at O L₀
  grind

#print axioms Scene.cost

end Torus.Projection.Box.Copies.Secant
