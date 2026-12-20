import TorusFiveBinaryShared

/-! Any full configuration at the second level gives a pair of ovals with
one or two common points, and a two-colouring on each private part. -/
namespace Torus.BinaryCases
open Finset
variable {p : ℕ}

def Colored (A B : Finset (XY p)) : Prop :=
  ∃ tint : XY p → Bit, ∀ x ∈ A, x ∉ B → ∀ y ∈ A, y ∉ B → x ≠ y →
    ∀ z ∈ B, det x y z = 0 → tint x ≠ tint y

structure Couple (p : ℕ) where
  hp : p.Prime
  large : 11 ≤ p
  A : Finset (XY p)
  B : Finset (XY p)
  O : XY p
  ha : Arc A
  hb : Arc B
  ca : A.card = p+1
  cb : B.card = p+1
  oa : O ∈ A
  ob : O ∈ B
  few : (A ∩ B).card ≤ 2
  left : Colored A B
  right : Colored B A

namespace Board
variable (D : Board p 2)

theorem one_split : D.SplitAt 0 1 ∨ D.SplitAt 1 0 := by
  by_contra! h
  let A := D.band 0
  let B := D.band 1
  have n : (0:Bit) ≠ 1 := by decide
  have lim : (A ∩ B).card ≤ 4 := at_most_four (D:=D) n _ inter_subset_left
    (fun _ hx nx => absurd (mem_inter.mp hx).2 nx)
  have size := arc_bound D.hp D.ho (private_arc n h.1 h.2)
  have ds : Disjoint (A \ B) (B \ A) := disjoint_left.mpr
    fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [card_union_of_disjoint ds] at size
  have ca : (A \ B).card + (A ∩ B).card = p+1 :=
    (card_sdiff_add_card_inter A B).trans (D.band_size 0)
  have cb : (B \ A).card + (A ∩ B).card = p+1 := by
    rw [inter_comm,card_sdiff_add_card_inter]
    exact D.band_size 1
  have := D.large
  change (A \ B).card + (B \ A).card ≤ p+1 at size
  omega

variable {D} {r s : Bit}

theorem shared (rs : r ≠ s) (h : D.SplitAt r s) : (D.band r ∩ D.band s).Nonempty := by
  by_contra no
  have only (i) : D.Only i := by
    intro t ht mem
    have self : D.tag i ∈ D.band (D.row i) := D.tag_in D.row i
    change D.tag i ∈ D.band t at mem
    rcases (show ∀ x t r s : Bit, x ≠ t → r ≠ s → x = r ∧ t = s ∨ x = s ∧ t = r by
        decide) _ _ _ _ ht rs with ⟨a,b⟩|⟨a,b⟩ <;> rw [a] at self <;> rw [b] at mem
    · exact no ⟨_,mem_inter.mpr ⟨self,mem⟩⟩
    exact no ⟨_,mem_inter.mpr ⟨mem,self⟩⟩
  have pref : D.Prefix 2 := by
    intro i j
    have a := next_digit D.first (only i) (only j)
    simp only [digit,Int.ediv_one] at a
    exact (ZMod.intCast_eq_intCast_iff ..).mp a
  obtain ⟨x,_,y,_,ne⟩ := h
  exact ne (Prod.ext (next_digit D.first (only _) (only _))
    (next_digit pref (only _) (only _)))

theorem colored (D : Board p 2) (rs : r ≠ s) : Colored (D.band r) (D.band s) := by
  refine ⟨fun x => (D.code r x).2,?_⟩
  intro x hx nx y hy ny ne z hz line eq
  exact chord rs hx hy hz ne line (Prod.ext (low_eq rs hx hy nx ny) eq)

theorem pair (rs : r ≠ s) (h : D.SplitAt r s) : Nonempty (Couple p) := by
  obtain ⟨O,hO⟩ := shared rs h
  exact ⟨⟨D.hp,D.large,D.band r,D.band s,O,D.band_arc r,D.band_arc s,
    D.band_size r,D.band_size s,(mem_inter.mp hO).1,(mem_inter.mp hO).2,
    at_most_two rs h,D.colored rs,D.colored rs.symm⟩⟩

theorem couple (D : Board p 2) : Nonempty (Couple p) := by
  rcases D.one_split with h|h
  · exact pair (by decide : (0:Bit) ≠ 1) h
  exact pair (by decide : (1:Bit) ≠ 0) h

#print axioms couple
end Board
end Torus.BinaryCases
