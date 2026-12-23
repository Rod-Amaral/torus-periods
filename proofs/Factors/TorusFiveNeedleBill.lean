import TorusFiveNeedleRate
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

theorem Board.expensive (h:Board q p f) (thick:2<(pile f u).card) (at_u:low q (f i)=u) :
    3*q ≤ 2*(∑ L∈selected p f u, contribution f u i L)+2 := by
  have cmp := sum_le_sum (s:=univ) (fun t _ => h.point_cost (hit_at (p:=p) f i t) at_u)
  simp only [sum_add_distrib,←mul_sum,mass_at,h.size,sum_const,card_univ,
    Fintype.card_option,ZMod.card,smul_eq_mul] at cmp
  have a := Nat.mul_le_mul_left (3*q) (h.two_cost thick at_u)
  have b := convert_sum f u i (selected p f u)
  have ge : 0<copies p f i := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have d := Nat.le_mul_of_pos_right p ge
  nlinarith only [cmp,a,b,d]

theorem Board.more (h:Board q p f) (thick:2<(pile f u).card) (at_u:low q (f i)=u)
    (L:Option P × P) :
    q ≤ 2*(∑ M∈(selected p f u).erase L, contribution f u i M)+4 := by
  have e := h.expensive thick at_u
  by_cases a:L∈selected p f u
  · rw [←sum_erase_add _ _ a] at e
    have le : contribution f u i L≤q+1 := by
      unfold contribution
      split
      · exact h.on_row u L
      omega
    omega
  rw [erase_eq_of_notMem a]
  omega

omit [Fact q.Prime] in
theorem subtotal (three:∀ i, copies p f i≤3) (u:Q) (ne:M≠L) :
    (∑ i∈ray f (stripe f u) L,contribution f u i M) ≤
      3*(ray f (stripe f u) M).card := by
  let V := (ray f (stripe f u) L).filter fun i => i∈ray f univ M
  have sm : V.card ≤ 3 := by
    rcases V.eq_empty_or_nonempty with e|⟨j,hj⟩
    · simp [e]
    apply le_trans _ (three j)
    apply card_le_card
    intro i hi
    obtain ⟨il,im⟩ := mem_filter.mp hi
    obtain ⟨jl,jm⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _,unique_hit ne im (subray il) jm (subray jl)⟩
  unfold contribution
  rw [←sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ sm

#print axioms Board.expensive
end Torus.Bridge
