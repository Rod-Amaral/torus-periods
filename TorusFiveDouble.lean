import TorusFiveSharedFew

/-! The two selected values in each block persist across blocks.
    Each must therefore occur at least twice in every row. -/
namespace Torus.Five.Profile.Sheet
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Sheet T) {x y i j k c h s : K} {u v : I}

theorem double_of_success (ht : Valid T) (all : ∀ i, ∃ h l, (P.block i).success h l) :
    ∀ i, (prefixLayer T P.a).Double i := by
  unfold Band.success at all
  choose f g ne a b cond using all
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
  intro i
  have first (j : K) := large j _ (support ne sep i j _ (Or.inl rfl))
  have second (j : K) := large j _ (support ne sep i j _ (Or.inr rfl))
  obtain ⟨u,v⟩ := cond i (P.shared_few ht (ne i) first second i)
    (P.shared_few ht (ne i).symm second first i)
  obtain ⟨r,hr⟩ := (P.block i).marked_row (a i)
  exact ⟨f i,g i,ne i,⟨fun j => (u j).trans (P.covered _ _ _),
    r,hr.trans (P.covered _ _ _)⟩,fun j => (v j).trans (P.covered _ _ _)⟩

theorem failed (ht : Valid T) : ∃ i, ∀ h l, ¬ (P.block i).success h l := by
  obtain ⟨i,no⟩ := sparse125 ht P.a
  by_contra! h
  exact no (P.double_of_success ht h i)

#print axioms double_of_success
#print axioms failed
end Torus.Five.Profile.Sheet
