import TorusFiveRoom

/-! Each other large row uses a different terminal direction. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

theorem center {R : Stack T} {S : Finset K} (ht : Valid T)
    (hi : i ∈ S) (hs : ∀ j ∈ S, R.row j=G.batch c j)
    (size : ∀ j ∈ S, 3 ≤ G.mass c j) :
    S.card ≤ (G.room c i).card + 1 := by
  have large (j : K) (hj : j ∈ S) : 3 ≤ (R.row j).card := by
    rw [hs j hj,G.batch_card]
    exact size j hj
  have inj : Set.InjOn (sec R.c i) ↑(S.erase i) := by
    intro j hj k hk e
    obtain ⟨ji,hj⟩ := mem_erase.mp hj
    obtain ⟨ki,hk⟩ := mem_erase.mp hk
    by_contra! jk
    exact R.angle ht (large _ hi) (large _ hj) (large _ hk) ji ki jk e
  have sub : (S.erase i).image (sec R.c i) ⊆ G.room c i := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    obtain ⟨ji,hj⟩ := mem_erase.mp hj
    exact G.in_room (hs i hi) ji (lt_of_lt_of_le (by decide : 0<3) (large j hj))
  have p := card_le_card sub
  rw [card_image_iff.mpr inj,card_erase_of_mem hi] at p
  omega

theorem terminal_size (ht : Valid T) {S : Finset K}
    (fixed : ∀ j ∈ S, G.Uniform c j b)
    (size : ∀ j ∈ S, 3 ≤ G.mass c j)
    (num : ∀ j ∈ S, 6 ≤ G.mass c j+(G.slants c).card)
    (hi : i ∈ S) : S.card ≤ 3 ∧ (4 ≤ G.mass c i → S.card ≤ 2) := by
  obtain ⟨R,hr⟩ := G.late_stack ht fixed
    (fun j hj => lt_of_lt_of_le (by decide : 0<3) (size j hj)) num
  have n := G.center ht hi hr size
  have p := G.room_limits ht (fixed i hi) (size i hi) (num i hi)
  omega

theorem capped (ht : Valid T) {S : Finset K} (w : ∀ j, ∃ l, G.val j l ≠ c)
    (size : ∀ j ∈ S, 3 ≤ G.mass c j)
    (many : 6 ≤ S.card+(G.slants c).card)
    (num : ∀ j ∈ S, 6 ≤ G.mass c j+(G.slants c).card)
    (hi : i ∈ S) : S.card ≤ 3 ∧ (4 ≤ G.mass c i → S.card ≤ 2) := by
  obtain ⟨_,fixed⟩ := G.same_fourth ht w size many ⟨i,hi⟩
  exact G.terminal_size ht fixed size num hi

#print axioms capped
end Torus.Five.Profile.Band
