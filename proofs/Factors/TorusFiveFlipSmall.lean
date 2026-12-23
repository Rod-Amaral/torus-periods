import TorusFiveSinglePeriod
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem Feasible.last_pair (h:Feasible 2 (a+2) (2*(a+2)-1) z)
    (b:Prefix 2 (a+2) a z) :
    ∃ S:Finset ℕ, S.card≤2 ∧ ∀ x<2^(a+2), ∀ y<2^(a+2),
      x∉S → y∉S → (2:ℤ)^(a+1)∣z y-z x := by
  by_cases same:Prefix 2 (a+2) (a+1) z
  · exact ⟨∅,by simp,fun x hx y hy _ _ => same x hx y hy⟩
  obtain ⟨x,hx,len,_⟩ := h.single_bit le_rfl b same
  obtain ⟨f,v⟩ := b.tint
  refine ⟨(range (2^(a+2))).filter (fun y => (2:ℤ)^(a+1) ∣ z y-z x),?_,?_⟩
  · rw [len,show a+2-(a+1)=1 by omega,pow_one]
  intro y hy r hr u w
  have cmp (j:ℕ) (hj:j<2^(a+2))
      (s:j∉(range (2^(a+2))).filter (fun y => (2:ℤ)^(a+1) ∣ z y-z x)) : f x≠f j :=
    fun e => s (mem_filter.mpr ⟨mem_range.mpr hj,(v.diff hx hj).mp e⟩)
  exact (v.diff hy hr).mp ((by decide : ∀ a b c:ZMod 2, a≠b → a≠c → b=c)
    _ _ _ (cmp y hy u) (cmp r hr w))

theorem miss_four {S:Finset ℕ} (size:S.card≤4) (i:ℕ) :
    ∃ x<5, 2*x+i∉S := by
  by_contra! no
  have sub : (range 5).image (fun x => 2*x+i) ⊆ S := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact no y (mem_range.mp hy)
  have e := (card_le_card sub).trans size
  rw [card_image_of_injective _ (fun x y h => by omega),card_range] at e
  omega

#print axioms Feasible.last_pair
end Torus.Pencil
