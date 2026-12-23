import TorusFiveArborOrbitRayDuskPalette
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

open Fill (Shade Sync)
variable [Fintype α] {G:Net α} {H M T:Finset α} {d:ℕ} (C:Painter G H M d)

def Painter.color (C:Painter G H M d) (x:α):Shade d:=
  if I:x∈M then (C.extra ⟨x,I⟩).val else value d (C.colour x)

theorem Painter.inside (I:x∈M):C.color x∈gaps d:=by
  rw [Painter.color,dite_eq_left I]
  exact (C.extra _).property

theorem Painter.outside (I:x∉M):C.color x=value d (C.colour x):=by
  rw [Painter.color,dite_eq_right I]

theorem Painter.fence (I:x∈H ∪ fan G M):C.color x=top d:=by
  rw [C.outside (fun E=>C.clean.avoid E I),C.wall _ I,top]

theorem Painter.signal (I:x∈M) (E:G.edge x y):
    y∉M ∧ ¬Sync (C.color x) (C.color y) 0 ∧ ¬Sync 0 (C.color x) (C.color y):=by
  have P:=C.fence (x:=y) (mem_union_right _ (fan_member.mpr ⟨x,I,E⟩))
  rw [P]
  have V:=gap_split C.pos (C.inside I)
  exact ⟨fun J=>C.clean.leaves _ I _ J E,V.1,fun H=>V.2 H.symm⟩

theorem Painter.proper (E:G.edge x y):¬Sync (C.color x) (C.color y) 0:=by
  by_cases X:x∈M
  · exact (C.signal X E).2.1
  by_cases Y:y∈M
  · exact fun H=>(C.signal Y (G.sym E)).2.1 H.symm
  rw [C.outside X,C.outside Y]
  exact fun H=>C.valid _ (mem_compl.mpr X) _ (mem_compl.mpr Y) E (resolve H)

theorem Painter.special (I:x∈M) (N:C.color x=C.color y):x=y:=by
  by_cases J:y∈M
  · rw [Painter.color,Painter.color,dite_eq_left I,dite_eq_left J] at N
    exact congrArg Subtype.val (C.extra.injective (Subtype.ext N))
  rw [C.outside J] at N
  exact (gap_avoid (C.inside I) _ N).elim

end
end Torus.Duplex.Dusk
