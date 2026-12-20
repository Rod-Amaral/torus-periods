import TorusFiveParallel

/-! A terminal cell of size four has at most one exterior direction. -/
namespace Torus.Five.Profile.Slice
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {S : Finset K} (G : Slice T 3 S) {a b c d : K}

theorem sec_notfree (ht : Valid T) (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b) :
    sec G.val a b ∉ G.free := by
  intro m
  exact G.avoids ht ha hb ab (Or.inr rfl) ((G.mem_free _).mp m _ ha)
    (div_mul_cancel₀ _ (sub_ne_zero.mpr ab.symm)).symm

theorem sec_ne (ht : Valid T) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : sec G.val a b ≠ sec G.val a c := by
  intro e
  apply bc
  exact G.separate ht ha hb hc ab ac (s:=sec G.val a b) (Or.inr rfl)
    (div_mul_cancel₀ _ (sub_ne_zero.mpr ab.symm)).symm
    (by rw [e,sec,div_mul_cancel₀ _ (sub_ne_zero.mpr ac.symm)])

theorem parallel (ht : Valid T) (size : 2 ≤ G.free.card)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (cd : c ≠ d) : sec G.val a b=sec G.val c d := by
  have pq := G.sec_ne ht ha hb hc ab ac bc
  have pr := G.sec_ne ht ha hb hd ab ad bd
  have qr := G.sec_ne ht ha hc hd ac ad cd
  have qs := G.sec_ne ht hc ha hd ac.symm cd ad
  rw [sec_equal G.val c a] at qs
  have rs := G.sec_ne ht hd ha hc ad.symm cd.symm ac
  rw [sec_equal G.val d a,sec_equal G.val d c] at rs
  by_contra ps
  have ub := card_le_card (subset_univ (insert (sec G.val a b) (insert (sec G.val a c)
    (insert (sec G.val a d) (insert (sec G.val c d) G.free)))))
  rw [card_insert_of_notMem (by simp [pq,pr,ps,G.sec_notfree ht ha hb ab]),
    card_insert_of_notMem (by simp [qr,qs,G.sec_notfree ht ha hc ac]),
    card_insert_of_notMem (by simp [rs,G.sec_notfree ht ha hd ad]),
    card_insert_of_notMem (G.sec_notfree ht hc hd cd),card_univ,ZMod.card] at ub
  omega

theorem four_limit (ht : Valid T) (size : 4 ≤ S.card) : G.free.card ≤ 1 := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b,hb,c,hc,d,hd,bc,bd,cd⟩ := get_three (S.erase a) (by rw [card_erase_of_mem ha];omega)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  obtain ⟨da,hd⟩ := mem_erase.mp hd
  by_contra! h
  exact four_arcs ba.symm ca.symm da.symm bc bd cd
    (G.parallel ht h ha hb hc hd ba.symm ca.symm da.symm bc bd cd)
    (G.parallel ht h ha hc hb hd ca.symm ba.symm da.symm bc.symm cd bd)
    (G.parallel ht h ha hd hb hc da.symm ba.symm ca.symm bd.symm cd.symm bc)
    (G.sec_ne ht ha hb hc ba.symm ca.symm bc) (G.sec_ne ht ha hb hd ba.symm da.symm bd)

#print axioms four_limit
end Torus.Five.Profile.Slice
