import TorusFiveNeedleMass
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

theorem Board.on_row (h:Board q p f) (u:Q) (L:Option P × P) :
    (ray f (stripe f u) L).card≤q+1 :=
  h.at_most (u:=u) (fun _ a => (mem_filter.mp a).2) L

theorem Board.partner (h:Board q p f) (hit:i∈ray f univ L) (at_u:low q (f i)=u)
    (many:q+1<(ray f univ L).card) :
    ∃ v:Q, v≠u ∧ L∉solo p f v ∧
      ray f (foreignRow f u) L=ray f (stripe f v) L := by
  have e := away_sum f u L
  have c := h.on_row u L
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(ray f (foreignRow f u) L).card by omega)
  have ne := (mem_filter.mp (mem_filter.mp hj).1).2
  have nu : low q (f j)≠low q (f i) := by rwa [at_u]
  refine ⟨_,ne,fun h => nu ((mem_filter.mp ((mem_filter.mp h).2.2 hit)).2.symm),?_⟩
  ext k
  constructor
  · intro hk
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,(mem_filter.mp hk).2⟩
    by_contra v
    have ku : low q (f k)≠low q (f i) := by
      rw [at_u];exact (mem_filter.mp (mem_filter.mp hk).1).2
    exact many.not_ge (h.triad hit (subray hj) (subray hk) nu.symm ku.symm (Ne.symm v))
  intro hk
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun e' =>
    ne ((mem_filter.mp (mem_filter.mp hk).1).2.symm.trans e')⟩,(mem_filter.mp hk).2⟩

noncomputable def exported (p:ℕ) [Fact p.Prime] (f:I→Point) (u:Q) :=
  (foreignRow f u).filter fun j => low q (f j)∈danger p f q

theorem Board.on_label (h:Board q p f) (hit:i∈ray f univ L) (at_u:low q (f i)=u) :
    copies p f i ≤ (ray f (stripe f u) L).card := by
  refine card_le_card ?_
  intro j hj
  have e := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(h.fixed e).trans at_u⟩,
    (offset_eq e _).trans (mem_filter.mp hit).2⟩

theorem Board.directions (h:Board q p f) (large:8≤q)
    (hit:i∈ray f univ L) (at_u:low q (f i)=u) (mult:4≤copies p f i) :
    q*((ray f (foreignRow f u) L).card + 3) ≤
      q*q+8*(ray f (exported p f u) L).card := by
  have e := away_sum f u L
  have ge := h.on_label hit at_u
  by_cases many : q+1<(ray f univ L).card
  · obtain ⟨v,_,diff,eq⟩ := h.partner hit at_u many
    have val := h.on_row v L
    rw [eq]
    by_cases big : q≤2*(ray f (stripe f v) L).card
    · have r := h.dangerous diff big
      have sub : ray f (stripe f v) L ⊆ ray f (exported p f u) L := by
        intro j hj
        have g := (mem_filter.mp (mem_filter.mp hj).1).2
        rw [←eq] at hj
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hj).1,g.symm ▸ r⟩,(mem_filter.mp hj).2⟩
      have b := card_le_card sub
      nlinarith
    exact (Nat.mul_le_mul_left q (show (ray f (stripe f v) L).card + 3≤q by omega)).trans
      (Nat.le_add_right _ _)
  exact (Nat.mul_le_mul_left q (show (ray f (foreignRow f u) L).card + 3≤q by omega)).trans
    (Nat.le_add_right _ _)

#print axioms Board.directions
end Torus.Bridge
