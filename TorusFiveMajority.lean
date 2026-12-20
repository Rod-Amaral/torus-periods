import TorusFiveTight

/-! The second output digit has a common value in at least
    four of the five rows of each block. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x y i j k b c : K}

theorem singleton (ht : Valid T) (f : ∀ i, P.F x i=b)
    (ne : c ≠ b) : (fiber (P.F y) c).card ≤ 1 := by
  by_contra! h
  obtain ⟨j,hj⟩ := card_pos.mp (lt_trans (by decide : 0 < 1) h)
  have change : P.F y j ≠ b := by rw [(mem_filter.mp hj).2];exact ne
  have diff : y ≠ x := fun e => change (e ▸ f j)
  obtain ⟨r,l,m,p⟩ := P.two_values ht f change
  obtain ⟨s,sn,join⟩ := Cluster.join_exists (G:=P.section1 x b) (H:=P.section1 y c) diff ne
  exact h.not_ge (join.two_sizes ht sn (fun i => P.rows_mem.mpr (f i)) p.diff
    (by have := p.low;omega) p.high p.more p.less)

theorem majority (ht : Valid T) (f : ∀ i, P.F x i=b) (y : K) :
    4 ≤ (fiber (P.F y) b).card :=
  single_exceptions (P.clean ht y) (fun _ ne => P.singleton ht f ne)

theorem agrees (ht : Valid T) (f : ∀ i, P.F x i=b) (g : ∀ i, P.F y i=c) : c=b := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<4) (P.majority ht f y))
  exact (g i).symm.trans (mem_filter.mp hi).2

theorem unique_out (ht : Valid T) (f : ∀ i, P.F x i=b) (y : K) :
    ∃ j, ∀ i, i ≠ j → P.F y i=b := by
  let S := (fiber (P.F y) b)ᶜ
  have small : S.card ≤ 1 := by
    have := P.majority ht f y
    unfold S
    rw [card_compl,ZMod.card]
    omega
  by_cases e : ∀ i, P.F y i=b
  · exact ⟨0,fun i _ => e i⟩
  push Not at e
  obtain ⟨j,hj⟩ := e
  refine ⟨j,fun i ne => ?_⟩
  by_contra h
  exact ne (card_le_one.mp small i (by simp [S,fiber,h]) j (by simp [S,fiber,hj]))

#print axioms majority
end Torus.Five.Profile.Board

namespace Torus.Five.Profile
open Torus.Pencil
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

theorem majority125 (ht : Valid T) :
    ∃ a : ℤ, ∀ x : K, ∃ j : K, ∀ i, i ≠ j → ∀ k,
      ((T (index x i k)).val:ℤ) ≡ a [ZMOD 25] := by
  obtain ⟨P⟩ := Board.exists_board ht
  obtain ⟨x,b,f⟩ := P.constant_block ht
  refine ⟨rep P.a+5*rep b,fun y => ?_⟩
  obtain ⟨j,e⟩ := P.unique_out ht f y
  refine ⟨j,fun i ne k => ?_⟩
  rw [P.code,e i ne]
  exact Int.modEq_iff_dvd.mpr ⟨-P.Z y i k,by ring⟩

#print axioms majority125
end Torus.Five.Profile
