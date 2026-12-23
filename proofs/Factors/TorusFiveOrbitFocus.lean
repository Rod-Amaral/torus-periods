import TorusFiveOrbitPress
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

theorem Board.focus (h:Board q p f) {c:ℕ} (hc:c≤1) (thick:2+c≤(pile f u).card)
    (L:Option P × P) {b:ℕ} (peak:∀ M:Option P × P, (ray f (stripe f u) M).card ≤ b) :
    let V := ray f (stripe f u) L
    let A := V.image fun i => xy p (f i)
    q*V.card+A.card*((q+1)*c) ≤ A.card*(q+1)+(rare p f u).card*b := by
  intro V A
  let J := (rare p f u).erase L
  let g (i:I) := xy p (f i)
  have pick (x:A) : ∃ i∈V, xy p (f i)=x.val := mem_image.mp x.property
  choose i ih ie using pick
  have raw (x:A) : q*copies p f (i x)+(q+1)*c≤(q+1)+
      ∑ M∈J,contribution f u (i x) M := by
    have e := h.pressure hc thick (mem_filter.mp (mem_filter.mp (ih x)).1).2
    apply e.trans
    by_cases v:L∈rare p f u
    · rw [←add_sum_erase _ _ v]
      have le : contribution f u (i x) L ≤ q+1 := by
        unfold contribution
        split
        · exact h.on_row u L
        exact Nat.zero_le _
      exact Nat.add_le_add_right le _
    unfold J
    rw [erase_eq_of_notMem v]
    exact Nat.le_add_left _ _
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
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,sum_add_distrib,sum_const,
    smul_eq_mul,sum_comm,card_univ,Fintype.card_coe] at total
  have up : ∑ M∈J,∑ x:A,contribution f u (i x) M ≤ (rare p f u).card*b := by
    have e := sum_le_sum small
    rw [sum_const,smul_eq_mul] at e
    exact e.trans (Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _)))
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left q bound) _).trans
    (total.trans (Nat.add_le_add_left up _))

#print axioms Board.focus
end Torus.Bridge
