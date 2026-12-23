import TorusFiveOrbitNotable
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

theorem Board.cloud (h:Board q p f) (thick:2<(pile f u).card) (large:4≤q)
    (L:Option P × P) {b:ℕ} (peak:∀ M:Option P × P, (ray f (stripe f u) M).card ≤ b) :
    let V := ray f (stripe f u) L
    (q-4)*V.card ≤ 2*((notable p f u).card*b) := by
  intro V
  let A := V.image fun i => xy p (f i)
  let J := (notable p f u).erase L
  let g (i:I) := xy p (f i)
  have pick (x:A) : ∃ i∈V, xy p (f i)=x.val := mem_image.mp x.property
  choose i ih ie using pick
  have raw (x:A) : (q-4)*copies p f (i x) ≤ 2*∑ M∈J,contribution f u (i x) M := by
    have e := h.rich thick (mem_filter.mp (mem_filter.mp (ih x)).1).2
    have ge : 0<copies p f (i x) := card_pos.mpr ⟨i x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have d := Nat.le_mul_of_pos_right (q+4) ge
    have r : (q-4)*copies p f (i x) + 4*copies p f (i x) = q*copies p f (i x) := by
      rw [←add_mul,Nat.sub_add_cancel large]
    by_cases v:L∈notable p f u
    · rw [←add_sum_erase _ _ v] at e
      have le : contribution f u (i x) L ≤ q+1 := by
        unfold contribution
        split
        · exact h.on_row u L
        exact Nat.zero_le _
      unfold J
      nlinarith only [le,d,e,r]
    unfold J
    rw [erase_eq_of_notMem v]
    nlinarith only [e,r,ge]
  have bound : V.card ≤ ∑ x:A, copies p f (i x) := by
    let count (x:XY p) := (V.filter fun j => g j=x).card
    have e : ∑ x∈A,count x=V.card := by
      unfold count
      rw [sum_card_fiberwise_eq_card_filter V A g,
        filter_true_of_mem (fun j hj => mem_image_of_mem g hj)]
    rw [←e,←sum_attach]
    apply sum_le_sum
    intro x _
    unfold copies
    rw [ie]
    exact card_le_card (filter_subset_filter _ (subset_univ V))
  have small (M) (hm:M∈J) : ∑ x:A, contribution f u (i x) M ≤ b := by
    let F := univ.filter fun x:A => i x∈ray f univ M
    have le : F.card≤1 := by
      apply card_le_one.mpr
      intro x hx y hy
      apply Subtype.ext
      rw [←ie,←ie]
      exact unique_hit (mem_erase.mp hm).1 (mem_filter.mp hx).2 (subray (ih x))
        (mem_filter.mp hy).2 (subray (ih y))
    unfold contribution
    rw [←sum_filter,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul le (peak M)).trans (by rw [one_mul])
  have total := sum_le_sum (s:=univ) (fun x _ => raw x)
  rw [←mul_sum,←mul_sum,sum_comm (f:=fun x:A => fun M => contribution f u (i x) M)] at total
  have up : ∑ M∈J,∑ x:A,contribution f u (i x) M ≤ (notable p f u).card*b := by
    have e := sum_le_sum small
    rw [sum_const,smul_eq_mul] at e
    exact e.trans (Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _)))
  exact (Nat.mul_le_mul_left _ bound).trans (total.trans (Nat.mul_le_mul_left 2 up))

theorem Board.needs (h:Board q p f) (thick:2<(pile f u).card) (large:4≤q) :
    q≤2*(notable p f u).card+4 := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt thick)
  have su : i∈stripe f u := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  let m (L:Option P × P) := (ray f (stripe f u) L).card
  obtain ⟨L,_,peak⟩ := exists_max_image univ m univ_nonempty
  have pos : 0<m L := by
    have non : 0<m (atLabel f i none) := card_pos.mpr ⟨i,mem_filter.mpr ⟨su,rfl⟩⟩
    exact non.trans_le (peak _ (mem_univ _))
  have e := h.cloud thick large L (b:=m L) (fun M => peak M (mem_univ _))
  rw [←mul_assoc] at e
  have r : q-4≤2*(notable p f u).card := Nat.le_of_mul_le_mul_right e pos
  omega

#print axioms Board.needs
end Torus.Bridge
