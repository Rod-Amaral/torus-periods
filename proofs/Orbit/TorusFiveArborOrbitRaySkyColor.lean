import TorusFiveArborOrbitRaySkyTile
namespace Torus.Duplex.Sky
open Fill Finset Dusk
open scoped Classical
noncomputable section
variable {q k d n h:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {u v w:ZMod q}

variable {T:Tile q k d} (U:Team T)

theorem Team.special (I:v∈U.M) (E:U.line v=U.line w):v=w:=by
  by_cases J:w∈U.M
  · rw [Team.line,Team.line,dite_eq_left I,dite_eq_left J] at E
    exact congrArg Subtype.val (U.place.injective (Subtype.ext E))
  have X:=U.extra I
  have B:=spare_far X
  by_cases P:w∈T.J
  · rw [E,U.sign P] at B
    exact (B (tag_first _ _)).elim
  rcases U.ordinary J P with ⟨_,H⟩|H
  · rw [E,H] at B
    exact (B (edge_first _ _)).elim
  exact (spare_ne X _ (E.trans H)).elim

theorem Team.neighbor (I:v∈U.M) (E:T.G.edge v w):
    w∉U.M ∧ U.line w=edge k d:=by
  have W:w∈U.wall:=fence_mem.mpr (.inr (fan_member.mpr ⟨v,I,E⟩))
  exact ⟨fun J=>U.free.avoid J W,U.fixed W⟩

theorem Team.matched (I:v∈U.M) (E:T.G.edge v w) (i:Shade d):
    ¬Sync (U.line v) (U.line w) (tag k i) ∧ ¬Sync (tag k i) (U.line v) (U.line w):=by
  rw [(U.neighbor I E).2]
  exact ⟨far_tag (spare_far (U.extra I)) (edge_first _ _) i,
    apart (by omega) (tag_first k i) (spare_far (U.extra I)) (edge_first _ _)⟩

theorem Team.mixed (V:v∈T.J) (I:w∉U.M) (W:w∉T.J) (i:Shade d):
    ¬Sync (U.line v) (U.line w) (tag k i):=by
  rw [U.sign V]
  rcases U.ordinary I W with ⟨_,H⟩|H
  · rw [H]
    exact tag_edge i _ _
  rw [H]
  exact fun E=>far_tag (small_far _ _) (tag_first _ _) i E.symm

theorem Team.two (I:v∉U.M) (J:w∉U.M) (V:v∉T.J) (W:w∉T.J) (E:T.G.edge v w) (i:Shade d):
    ¬Sync (U.line v) (U.line w) (tag k i):=by
  rcases U.ordinary I V with ⟨X,P⟩|P <;> rcases U.ordinary J W with ⟨Y,R⟩|R <;> rw [P,R]
  · exact (U.free.wall _ X _ Y E).elim
  · exact fun H=>far_tag (small_far _ _) (edge_first _ _) i H.symm
  · exact far_tag (small_far _ _) (edge_first _ _) i
  exact small_tag i (T.color _ (mem_univ _) _ (mem_univ _) E)

end
end Torus.Duplex.Sky
