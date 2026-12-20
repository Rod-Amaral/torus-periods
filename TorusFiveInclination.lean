import TorusFiveNoShare

/-! A common third digit over at least three rows forces all matching
    second digits in the other blocks onto a single inclined line, if one
    of them occurs at least twice there. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x y i j b c : K}

theorem group_rows (ht : Valid T) (act : P.allActive)
    (h : ∀ i ∈ fiber (P.F x) b, P.A x i = c) :
    (P.group ht act x b c).rows=fiber (P.F x) b := by
  change (fiber (P.F x) b).filter (fun i => P.A x i=c) = _
  exact filter_true_of_mem h

theorem member_group (ht : Valid T) (act : P.allActive) (hi : i ∈ fiber (P.F x) b) :
    (P.group ht act x b (P.A x i)).rows.Nonempty :=
  ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩

theorem unshared (ht : Valid T) (act : P.allActive)
    (rich : 3 ≤ (fiber (P.F x) b).card) (same : ∀ i ∈ fiber (P.F x) b, P.A x i = c)
    (yx : y ≠ x) (pair : 2 ≤ (fiber (P.F y) b).card) :
    ∃ j ∈ fiber (P.F y) b, P.A y j ≠ c := by
  by_contra! h
  have g : 3 ≤ (P.group ht act x b c).rows.card := by rwa [P.group_rows ht act same]
  have q : 2 ≤ (P.group ht act y b c).rows.card := by rwa [P.group_rows ht act h]
  exact (P.selected ht act x b c).no_share (P.selected ht act y b c) ht yx rfl g q

theorem inclination (ht : Valid T) (act : P.allActive)
    (rich : 3 ≤ (fiber (P.F x) b).card) (yx : y ≠ x)
    (pair : 2 ≤ (fiber (P.F y) b).card) :
    ∃ s t : K, s ≠ 0 ∧ ∀ u, (P.group ht act u b (s*u+t)).rows=fiber (P.F u) b := by
  obtain ⟨c,same⟩ := P.common ht act rich
  obtain ⟨j,hj,ne⟩ := P.unshared ht act rich same yx pair
  let G := P.group ht act x b c
  let H := P.group ht act y b (P.A y j)
  have size : 3 ≤ G.rows.card := by unfold G; rwa [P.group_rows ht act same]
  have hg : G.rows.Nonempty := card_pos.mp (by omega)
  have hh : H.rows.Nonempty := P.member_group ht act hj
  obtain ⟨s,sn,p⟩ := Cluster.join_exists (G:=G) (H:=H) yx ne
  have fix := P.selected ht act x b c
  refine ⟨s,c-s*x,sn,fun u => P.group_rows ht act ?_⟩
  intro i hi
  by_cases ux : u=x
  · subst u
    rw [same i hi]
    ring
  let L := P.group ht act u b (P.A u i)
  have hl : L.rows.Nonempty := P.member_group ht act hi
  have neq : P.A u i ≠ c := fun eq => fix.mixed (P.selected ht act u b (P.A u i))
    ht ux eq p hg hl hh
  obtain ⟨v,_,q⟩ := Cluster.join_exists (G:=G) (H:=L) ux neq
  have e : s=v := fix.unique_slope ht size p q hh hl
  have first : P.A u i-c=v*(u-x) := q.first
  rw [e]
  linear_combination first

#print axioms inclination
end Torus.Five.Profile.Board
