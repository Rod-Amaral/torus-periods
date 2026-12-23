import TorusFiveShareHead
namespace Torus.Block.Share
open Digits Interleave Refine Pencil
variable {a b d m n k p q t j r l x y h:ℕ} {z:ℕ → ℤ}


noncomputable def slotAt (q:ℕ) : Fin (2*q^1) ≃ Slot q :=
  (Fintype.equivFinOfCardEq (α:=Slot q) (by simp [Slot])).symm

noncomputable def pt (l : ℕ) (z : ℕ → ℤ) (x : Idx q 1 p a) :=
  tile q 1 2 (l+1) z (basePt (slotAt q x.1.1))
    (tag q l (slotAt q x.1.1).2.val x.1.2) x.2

theorem separate [Fact q.Prime] (hz : Feasible q a (h+1) z) (ab : a≤h+1)
    (room:p≤q*(q^l/2)) {x y w : Idx q 1 p a} (xy : x≠y) (xw : x≠w) (yw : y≠w)
    (L : Flat ((q:ℤ)^(1+a)) ((q:ℤ)^(2+(l+1+h))) (pt l z x) (pt l z y) (pt l z w)) :
    x.1≠y.1 := by
  intro eq
  have hp := Tree.prime q
  have nz : (q:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have ne : x.2≠y.2 := fun e => xy (Prod.ext eq e)
  have size (i : Fin (p^1)) : i.val < q*(q^l/2) := (i.isLt.trans_eq (pow_one p)).trans_le room
  unfold pt at L
  rw [←eq] at L
  by_cases same : x.1.1=w.1.1
  · rw [←same,pow_add,pow_add _ 2] at L
    have fixed: ∀ {i:ℕ}, tag q l i x.1.2.val=tag q l i w.1.2.val → x.1=w.1 :=
      fun h => Prod.ext same (Fin.ext (tag_inj hp.pos (size _) (size _) h))
    apply one_block hz ab (tag_lt (x:=(slotAt q x.1.1).2.val) hp.pos (size x.1.2))
      (tag_lt (x:=(slotAt q x.1.1).2.val) hp.pos (size w.1.2)) x.2 y.2 w.2 ne
      (fun e d => xw (Prod.ext (fixed e) d)) (fun e d => yw (Prod.ext (eq.symm.trans (fixed e)) d))
    apply shrink (pow_ne_zero 1 nz) (pow_ne_zero 2 nz) L <;> simp [tile,word,mul_sub]
    ring
  simp only [change_tile,show 2+(l+1+h)=2+l+(1+h) by omega] at L
  have notEq: ¬ (q:ℤ)^(2+l) ∣ (headPt l (slotAt q w.1.1) w.1.2).2-
      (headPt l (slotAt q x.1.1) x.1.2).2 :=
    fun d=>same ((slotAt q).injective (head_unique hp (size _) (size _) d))
  exact apart hz ab (by decide:1≤1) notEq _ _ _ _ _ ne L

theorem projected (x : Idx q 1 p a) (l : ℕ) (z : ℕ → ℤ) :
    (pt l z x).1 ≡ (basePt (slotAt q x.1.1)).1 [ZMOD (q^1:ℕ)] ∧
    (pt l z x).2 ≡ (basePt (slotAt q x.1.1)).2 [ZMOD (q^2:ℕ)] := by
  simp only [pt,tile,Nat.cast_pow]
  exact ⟨low_dvd (dvd_refl _), low_dvd (dvd_refl _)⟩

#print axioms separate
end Torus.Block.Share
