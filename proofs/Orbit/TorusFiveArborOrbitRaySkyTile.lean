import TorusFiveArborOrbitRaySkySplit
namespace Torus.Duplex.Sky
open Fill Finset Dusk
open scoped Classical
noncomputable section
variable {q k d n h:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {u v w:ZMod q}

structure Tile (q k d:ℕ) [Fact q.Prime] where
  odd:2<q
  H:Finset (ZMod q)
  tip:ZMod q → ZMod q
  band:ZMod q → Shade d
  J:Finset (ZMod q)
  choice:ZMod q → Shade d
  distinct:Disjoint H J
  G:Net (ZMod q)
  coat:ZMod q → Fin k
  color:Proper G univ coat
  cap:∀u∈H,∀v∈H,u≠v → ∀w∈H,u≠w → v≠w →
    (v-u)*(tip w-tip u)≠(tip v-tip u)*(w-u)
  seam:∀u∈H,∀v∈H,u≠v → ∀w:ZMod q,
    (v-u)*(w^2-tip u)=(tip v-tip u)*(w-u) →
    w∈J ∧ band u≠band v ∧ (choice w=band u ∨ choice w=band v)
  chord:∀u∈H,∀v w:ZMod q,v≠w →
    (w-v)*(tip u-v^2)=(w^2-v^2)*(u-v) →
    G.edge v w ∧ (v∈J → w∈J → choice v≠choice w ∧ (band u=choice v ∨ band u=choice w))

structure Team (T:Tile q k d) where
  M:Finset (ZMod q)
  free:Guarded T.G T.H M
  mark:Disjoint T.J (zone T.G M)
  place:↥M ≃ ↥(spares k d)

variable {T:Tile q k d} (U:Team T)


def fence {α:Type} [Fintype α] (Γ:Net α) (H M:Finset α):Finset α:=H ∪ fan Γ M

variable {α:Type} [Fintype α] {Γ:Net α} {H M:Finset α} {a:α}

theorem fence_mem:a∈fence Γ H M ↔ a∈H ∨ a∈fan Γ M:=mem_union

theorem zone_mem:a∈zone Γ M ↔ a∈M ∨ a∈fan Γ M:=mem_union

def Team.wall (U:Team T):Finset F:=fence T.G T.H U.M

def Team.line (U:Team T) (v:F):Pool k d:=
  if I:v∈U.M then (U.place ⟨v,I⟩).val
  else if v∈U.wall then edge k d
  else if v∈T.J then tag k (T.choice v)
  else small d (T.coat v)

theorem Team.extra (I:v∈U.M):U.line v∈spares k d:=by
  rw [Team.line,dite_eq_left I]
  exact (U.place _).property

theorem Team.fixed (I:v∈U.wall):U.line v=edge k d:=by
  rw [Team.line,dite_eq_right (fun L=>U.free.avoid L I),ite_eq_left I]

theorem Team.sign (I:v∈T.J):U.line v=tag k (T.choice v):=by
  have E:v∉zone T.G U.M:=disjoint_left.mp U.mark I
  have B:v∉U.wall:=by
    intro V
    rcases fence_mem.mp V with V|V
    · exact disjoint_left.mp T.distinct V I
    exact E (zone_mem.mpr (.inr V))
  rw [Team.line,dite_eq_right (fun L=>E (home _ L)),ite_eq_right B,ite_eq_left I]

theorem Team.other (I:v∉U.M) (V:v∉U.wall) (J:v∉T.J):
    U.line v=small d (T.coat v):=by
  rw [Team.line,dite_eq_right I,ite_eq_right V,ite_eq_right J]

theorem Team.ordinary (I:v∉U.M) (X:v∉T.J):
    (v∈U.wall ∧ U.line v=edge k d) ∨ U.line v=small d (T.coat v):=by
  by_cases J:v∈U.wall
  · exact .inl ⟨J,U.fixed J⟩
  exact .inr (U.other I J X)

end
end Torus.Duplex.Sky
