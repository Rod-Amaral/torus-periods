import TorusFiveNeedleFew
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

theorem Board.pick_large (h:Board q p f) (hit:i∈ray f univ L) (at_u:low q (f i)=u)
    (many:q+1<(ray f univ L).card) :
    L∈selected p f u ∧ (ray f univ L).card≤q+1+(ray f (stripe f u) L).card := by
  obtain ⟨v,_,diff,eq⟩ := h.partner hit at_u many
  have a := away_sum f u L
  rw [eq] at a
  have sm := h.on_row v L
  refine ⟨?_,by omega⟩
  by_cases big : q≤4*(ray f (stripe f u) L).card
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,big⟩)
  have w : q≤2*(ray f (stripe f v) L).card := by omega
  exact mem_union_right _ (mem_biUnion.mpr ⟨v,h.dangerous diff w,mem_filter.mpr ⟨mem_univ _,w⟩⟩)

theorem Board.point_cost (h:Board q p f) (hit:i∈ray f univ L) (at_u:low q (f i)=u) :
    4*(ray f univ L).card + 3*q*(if L∈solo p f u then 1 else 0) ≤
      4*(q+1)+4*(if L∈selected p f u then (ray f (stripe f u) L).card else 0) := by
  by_cases yes : L∈solo p f u
  · rw [←solo_point yes,ite_eq_left yes]
    split
    · omega
    next no =>
      have lt : ¬q≤4*(ray f (stripe f u) L).card := fun v =>
        no (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,v⟩))
      omega
  rw [ite_eq_right yes]
  by_cases many : q+1<(ray f univ L).card
  · obtain ⟨e,le⟩ := h.pick_large hit at_u many
    rw [ite_eq_left e]
    omega
  omega

theorem Board.two_cost (h:Board q p f) (thick:2<(pile f u).card) (at_u:low q (f i)=u) :
    2≤∑ t:Option P, (if atLabel f i t∈solo p f u then 1 else 0 : ℕ) := by
  let c := col q (f i)
  have same := Nat.eq_of_mul_eq_mul_left (Tree.prime q).pos
    ((h.census c u).symm.trans (h.census 0 u))
  obtain ⟨L,hl,M,hm,ne,d,e⟩ := h.two_chords (c:=c) (mem_booth.mpr ⟨rfl,at_u⟩)
    (by rw [same];exact thick)
  rw [sum_boole,Nat.cast_id]
  exact one_lt_card.mpr ⟨L.1,mem_filter.mpr ⟨mem_univ _,by rw [at_eq d];exact hl⟩,
    M.1,mem_filter.mpr ⟨mem_univ _,by rw [at_eq e];exact hm⟩,ne⟩

noncomputable def contribution (f:I→Point) (u:Q) (i:I) (L:Option P × P) :=
  if i∈ray f univ L then (ray f (stripe f u) L).card else 0

omit [Fact q.Prime] in
theorem convert_sum (f:I→Point) (u:Q) (i:I) (J:Finset (Option P × P)) :
    (∑ t:Option P, if atLabel f i t∈J then (ray f (stripe f u) (atLabel f i t)).card else 0) ≤
    ∑ L∈J,contribution f u i L := by
  rw [←sum_filter]
  let V := univ.filter fun t:Option P => atLabel f i t∈J
  have sub : V.image (atLabel f i) ⊆ J := by
    intro L h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp ht).2
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_image (show Set.InjOn (atLabel f i : Option P → Option P × P) ↑V from fun _ _ _ _ e => congrArg Prod.fst e)]
  exact sum_le_sum fun t _ => by rw [contribution,ite_eq_left (hit_at _ _ _)]

#print axioms Board.point_cost
end Torus.Bridge
