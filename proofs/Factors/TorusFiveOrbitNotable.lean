import TorusFiveOrbitPack
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

noncomputable def notable (p:ℕ) [Fact p.Prime] (f:I→Point) (u:Q) :=
  dense p f u 4 ∪ (exceptional p f q).biUnion fun v => dense p f v 2

theorem Board.notable_limit (h:Board q p f) (b:Test q p)
    (large:40000≤q) (gap:2*q<p) (up:p≤4*q) (u:Q) :
    (notable p f u).card ≤ 19336 := by
  have three := h.three2 b large gap up
  have size := h.exceptional_le b gap up (by omega)
  have le := (card_biUnion_le (s:=exceptional p f q) (t:=fun v => dense p f v 2)).trans
    (sum_le_sum (s:=exceptional p f q) (fun v _ => h.dense_few b three v 2 large (by decide)))
  rw [sum_const,smul_eq_mul] at le
  have total := (card_union_le (dense p f u 4) ((exceptional p f q).biUnion fun v => dense p f v 2)).trans
    (Nat.add_le_add (h.dense_few b three u 4 large (by decide)) le)
  unfold notable
  norm_num at total
  omega

theorem Board.pick_notable (h:Board q p f) (hit:i∈ray f univ L) (at_u:low q (f i)=u)
    (many:q+1<(ray f univ L).card) :
    L∈notable p f u ∧ (ray f univ L).card≤q+1+(ray f (stripe f u) L).card := by
  obtain ⟨v,_,diff,eq⟩ := h.partner hit at_u many
  have a := away_sum f u L
  rw [eq] at a
  have sm := h.on_row v L
  refine ⟨?_,by omega⟩
  by_cases big : q≤4*(ray f (stripe f u) L).card
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,big⟩)
  have w : q≤2*(ray f (stripe f v) L).card := by omega
  exact mem_union_right _ (mem_biUnion.mpr ⟨v,h.flag diff w,mem_filter.mpr ⟨mem_univ _,w⟩⟩)

theorem Board.notable_cost (h:Board q p f) (hit:i∈ray f univ L) (at_u:low q (f i)=u) :
    4*(ray f univ L).card + 3*q*(if L∈solo p f u then 1 else 0) ≤
      4*(q+1)+4*(if L∈notable p f u then (ray f (stripe f u) L).card else 0) := by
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
  · obtain ⟨e,le⟩ := h.pick_notable hit at_u many
    rw [ite_eq_left e]
    omega
  omega

theorem Board.rich (h:Board q p f) (thick:2<(pile f u).card) (at_u:low q (f i)=u) :
    q+2*q*copies p f i ≤ 2*(∑ L∈notable p f u, contribution f u i L)+2 := by
  have cmp := sum_le_sum (s:=univ) (fun t _ => h.notable_cost (hit_at (p:=p) f i t) at_u)
  simp only [sum_add_distrib,←mul_sum,mass_at,h.size,sum_const,card_univ,
    Fintype.card_option,ZMod.card,smul_eq_mul] at cmp
  have a := Nat.mul_le_mul_left (3*q) (h.two_cost thick at_u)
  have b := convert_sum f u i (notable p f u)
  have ge : 0<copies p f i := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have d := Nat.le_mul_of_pos_right p ge
  nlinarith only [cmp,a,b,d,ge,h.lt]


#print axioms Board.rich
end Torus.Bridge
