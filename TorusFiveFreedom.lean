import TorusFiveSlice

/-! A terminal triple uses three distinct directions leaving at most two
    directions that can be supplied from outside at every point. -/
namespace Torus.Five.Profile.Slice
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {S : Finset K} (G : Slice T 3 S)

noncomputable def free : Finset K := by
  classical
  exact univ.filter (fun s => ∀ i ∈ S, Outside T (G.idx i) 3 s)

theorem mem_free (s : K) : s ∈ G.free ↔ ∀ i ∈ S, Outside T (G.idx i) 3 s := by
  classical
  simp [free]

theorem get_three (S : Finset K) (size : 3 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  have m : 1 < (S.erase x).card := by rw [card_erase_of_mem hx];omega
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp m
  obtain ⟨yx,hy⟩ := mem_erase.mp hy
  obtain ⟨zx,hz⟩ := mem_erase.mp hz
  exact ⟨x,hx,y,hy,z,hz,yx.symm,zx.symm,yz⟩

theorem limit (ht : Valid T) (size : 3 ≤ S.card) : G.free.card ≤ 2 := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := get_three _ size
  let a := sec G.val x y
  let b := sec G.val x z
  let c := sec G.val y z
  have A : G.val y-G.val x = a*(y-x) := (div_mul_cancel₀ _ (sub_ne_zero.mpr xy.symm)).symm
  have B : G.val z-G.val x = b*(z-x) := (div_mul_cancel₀ _ (sub_ne_zero.mpr xz.symm)).symm
  have C : G.val z-G.val y = c*(z-y) := (div_mul_cancel₀ _ (sub_ne_zero.mpr yz.symm)).symm
  have ab : a ≠ b := by
    intro e
    rw [e] at A
    exact yz (G.separate ht hx hy hz xy xz (Or.inr rfl) A B)
  have ac : a ≠ c := by
    intro e
    rw [e] at A
    exact xz (G.separate ht hy hx hz xy.symm yz (Or.inr rfl) (by linear_combination -A) C)
  have bc : b ≠ c := by
    intro e
    rw [e] at B
    exact xy (G.separate ht hz hx hy xz.symm yz.symm (s:=c) (Or.inr rfl)
      (by linear_combination -B) (by linear_combination -C))
  have p : a ∉ G.free := fun m => G.avoids ht hx hy xy (Or.inr rfl)
    ((G.mem_free a).mp m _ hx) A
  have q : b ∉ G.free := fun m => G.avoids ht hx hz xz (Or.inr rfl)
    ((G.mem_free b).mp m _ hx) B
  have r : c ∉ G.free := fun m => G.avoids ht hy hz yz (Or.inr rfl)
    ((G.mem_free c).mp m _ hy) C
  have ub := card_le_card (subset_univ (insert a (insert b (insert c G.free))))
  rw [card_insert_of_notMem (by simp [ab,ac,p]),card_insert_of_notMem (by simp [bc,q]),
    card_insert_of_notMem r,card_univ,ZMod.card] at ub
  omega

#print axioms limit
end Torus.Five.Profile.Slice
