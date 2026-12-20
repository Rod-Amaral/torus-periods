import TorusFiveBinaryScan
import TorusFiveBinaryGroups

/-! Extract one of the five shapes from any four distinct members. -/
namespace Torus.BinaryCases.Seven
open Finset

theorem included {a b c d : P}
    (ga : allowed a) (gb : allowed b) (gc : allowed c) (gd : allowed d)
    (ab : edge a b) (ac : edge a c) (ad : edge a d)
    (bc : edge b c) (bd : edge b d) (cd : edge c d)
    (abc : det a b c ≠ 0) (abd : det a b d ≠ 0)
    (acd : det a c d ≠ 0) (bcd : det b c d ≠ 0) :
    ∃ S ∈ shapes, ∀ x ∈ S, x = a ∨ x = b ∨ x = c ∨ x = d := by
  have ha := List.all_eq_true.mp rows a (grid_complete a ga)
  have hb := List.all_eq_true.mp ha b (grid_complete b gb)
  simp only [decide_eq_true ab,Bool.not_true,Bool.false_or] at hb
  have hc := List.all_eq_true.mp hb c (grid_complete c gc)
  simp only [decide_eq_true ac,decide_eq_true bc,decide_eq_true abc,Bool.and_self,
    Bool.not_true,Bool.false_or] at hc
  have hd := List.all_eq_true.mp hc d (grid_complete d gd)
  simp [ad,bd,cd,abd,acd,bcd,covers] at hd
  obtain ⟨S,hS,h⟩ := hd
  exact ⟨S,hS,fun x hx => h x.1 x.2 hx⟩

theorem impossible {U V W : List P} (hu : U ∈ shapes) (hv : V ∈ shapes)
    (hw : W ∈ shapes)
    (uv : fits U V) (vu : fits V U) (uw : fits U W) (wu : fits W U)
    (vw : fits V W) (wv : fits W V) : False := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp no_three U hu) V hv) W hw
  simp [uv,vu,uw,wu,vw,wv] at h

abbrev I := Fin 16
abbrev F := I → Point

theorem four {f : F} (cap : Cap 14 14 f) (A : XY 2) :
    ∃ i ∈ cell f A, ∃ j ∈ cell f A, ∃ k ∈ cell f A, ∃ l ∈ cell f A,
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  have c := groups_seven cap A
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (cell f A).card)
  obtain ⟨j,hj,jn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset I).card < (cell f A).card by simp [c])
  obtain ⟨k,hk,kn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset I).card < (cell f A).card by
      exact lt_of_le_of_lt (card_insert_le _ _) (by simp [c]))
  obtain ⟨l,hl,ln⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j,k} : Finset I).card < (cell f A).card by
      have := card_insert_le i ({j,k} : Finset I)
      have := card_insert_le j ({k} : Finset I)
      rw [card_singleton] at this
      omega)
  simp only [mem_insert,mem_singleton,not_or] at jn kn ln
  exact ⟨i,hi,j,hj,k,hk,l,hl,Ne.symm jn,Ne.symm kn.1,Ne.symm ln.1,
    Ne.symm kn.2,Ne.symm ln.2.1,Ne.symm ln.2.2⟩

#print axioms included
#print axioms impossible
#print axioms four
end Torus.BinaryCases.Seven
