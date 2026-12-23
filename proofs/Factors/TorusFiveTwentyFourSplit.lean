import TorusFiveTwentyFourCover

/-! A constant ternary digit and a matching binary tag. -/
namespace Torus.TwentyFour
open BinaryCases.Six
variable {B : Board} {r r' r'' : K} {s : Par}

def Graph.mono (A : Graph B r s) : Prop := ∀ x y, B.z (A.idx x) = B.z (A.idx y)
def Graph.high (A : Graph B r s) (x : H) : K := ↑((B.f (A.idx x)).2/3)

theorem Graph.separate (A : Graph B r s) (D : Graph B r' s) (nd : r ≠ r')
    (ha : A.mono) {x y : H} (ne : x ≠ y) (u : H)
    (line : Line 8 32 (B.f (A.idx x)) (B.f (A.idx y)) (B.f (D.idx u))) :
    A.high x ≠ A.high y := by
  intro eq
  apply B.avoid (A.inj.ne ne) (A.diff D nd x u) (A.diff D nd y u) line
  by_cases e : B.z (D.idx u)=B.z (A.idx x)
  · apply restore (ha y x) e
    rw [plane_det (by decide : Nat.Prime 3)]
    have he : xy 3 (shrink (B.f (A.idx x))) = xy 3 (shrink (B.f (A.idx y))) :=
      Prod.ext ((A.row x).trans (A.row y).symm) eq
    rw [he]
    simp [det]
  exact mixed (Prod.ext ((A.row x).trans (A.row y).symm) (ha x y)) e

theorem Graph.separated (A : Graph B r s) (D : Graph B r' s) (nd : r ≠ r')
    (ha : A.mono) (same : A.tag=D.tag) (x y : H) (ne : low x ≠ low y) :
    A.high x ≠ A.high y := by
  obtain ⟨t,ht,eq⟩ := A.join ne
  obtain ⟨u,_,_,hu,_⟩ := D.meets ht ((A.line_tag ht x).trans same)
  apply A.separate D nd ha (fun h => ne (congrArg low h)) u
  exact Board.ray_line t (A.par x) (A.par y) (D.par u)
    (by rwa [A.board_ray,A.board_ray]) (by rwa [D.board_ray,A.board_ray])

theorem Graph.split_tag (A : Graph B r s) (D : Graph B r' s) (E : Graph B r'' s)
    (nd : r ≠ r') (ne : r ≠ r'') (ha : A.mono) (same : A.tag=D.tag) : A.tag=E.tag := by
  by_contra bad
  have two (x : H) : ∃ u : H, low x=low u ∧ A.high x ≠ A.high u := by
    obtain ⟨y,t,h⟩ := A.other_tag E bad x
    obtain ⟨u,xu,eq,v⟩ := A.covered x t
    exact ⟨u,eq,A.separate E ne ha xu y (Board.lineW v h)⟩
  obtain ⟨u,hu,nu⟩ := two 0
  obtain ⟨v,hv,nv⟩ := two 1
  have cross := A.separated D nd ha same
  have few : ∀ a b c d : K, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c=d := by decide
  exact nv (few _ _ _ _ nu (cross 0 1 (by decide)) (cross 0 v (by rw [← hv];decide))
    (cross u 1 (by rw [← hu];decide)) (cross u v (by rw [← hu,← hv];decide)))

theorem Board.pick (T : Board) (a : K) : ∃ t : Par, ∃ A : Graph T a t, A.mono := by
  obtain ⟨A⟩ := T.graph a 0
  obtain ⟨D⟩ := T.graph a 1
  by_cases ha : A.mono
  · exact ⟨0,A,ha⟩
  unfold Graph.mono at ha
  push Not at ha
  obtain ⟨x,y,h⟩ := ha
  have ne (u v) : T.z (A.idx u) ≠ T.z (D.idx v) :=
    T.cross ((A.row u).trans (D.row v).symm) (by rw [A.par,D.par];decide)
  have few : ∀ a b c d : K, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c=d := by decide
  exact ⟨1,D,fun c d => few _ _ _ _ h (ne x c) (ne x d) (ne y c) (ne y d)⟩

#print axioms Graph.split_tag
#print axioms Board.pick
end Torus.TwentyFour
