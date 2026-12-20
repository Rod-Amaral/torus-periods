import TorusFiveEleven

/-! The two large values of the third digit must be common to all blocks. -/
namespace Torus.Five.Profile.Sheet
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Sheet T) {x y i j k c h s : K} {u v : I}

def LargePair (x : K) := ∃ h l, h ≠ l ∧
  11 ≤ (P.block x).total h ∧ 8 ≤ (P.block x).total l

theorem common_pair (ht : Valid T) (all : ∀ i, P.LargePair i) :
    ∃ h l, h ≠ l ∧ ∀ x, 8 ≤ (P.block x).total h ∧ 8 ≤ (P.block x).total l ∧
      (11 ≤ (P.block x).total h ∨ 11 ≤ (P.block x).total l) := by
  unfold LargePair at all
  choose f g ne a b using all
  have large (i u : K) (e : Entry f g i u) : 8 ≤ (P.block i).total u := by
    rcases e with rfl|rfl
    · exact (by decide : 8 ≤ 11).trans (a i)
    exact b i
  have sep : Separated f g := by
    intro i j k s ji ki sn u v
    have q := large j _ u
    have w := large k _ v
    apply P.eleven_eight ht sn ji.symm ki.symm (t:=f i-s*i)
    · rw [show s*i+(f i-s*i)=f i by ring];exact a i
    · rw [show s*j+(f i-s*i)=f i+s*(j-i) by ring];exact q
    rw [show s*k+(f i-s*i)=f i+s*(k-i) by ring];exact w
  refine ⟨f 0,g 0,ne 0,fun i => ⟨large i _ (support ne sep 0 i _ (Or.inl rfl)),
    large i _ (support ne sep 0 i _ (Or.inr rfl)),?_⟩⟩
  rcases support ne sep i 0 _ (Or.inl rfl) with e|e
  · rw [← e];exact Or.inl (a i)
  rw [← e];exact Or.inr (a i)

theorem wide (other : h ≠ c) (all : ∀ y, 8 ≤ (P.block y).total h) (x : K) :
    4 ≤ ((P.block x).slants c).card := by
  have sub : (univ.erase (0:K)) ⊆ (P.block x).slants c := by
    intro s hs
    have sn := (mem_erase.mp hs).1
    let y := x+(h-c)/s
    have diff : y ≠ x := by simpa [y] using div_ne_zero (sub_ne_zero.mpr other) sn
    have p := P.see diff (P.has_of_total ((by decide : 0<8).trans_le (all y))) other
    have e : (h-c)/(y-x)=s := by
      rw [div_eq_iff (sub_ne_zero.mpr diff)]
      unfold y
      rw [add_sub_cancel_left,mul_div_cancel₀ _ sn]
    rwa [e] at p
  have := card_le_card sub
  rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at this
  exact this

#print axioms common_pair
#print axioms wide
end Torus.Five.Profile.Sheet
