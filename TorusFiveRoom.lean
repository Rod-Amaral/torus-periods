import TorusFiveFourLimit

/-! Exterior directions of a large terminal cell. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

def finalSlice (p : G.Uniform c i b) (q : G.Fifth c b i z) :
    Slice T 3 (fiber (G.val i) c) where
  le := le_rfl
  idx := G.idx i
  inj := G.inj i
  Z := fun k => dropDigit (G.nextTail c b i k) z
  dx := G.horiz i
  dy := by
    intro k hk l hl
    have e : G.val i k=c := (mem_filter.mp hk).2
    have r : G.val i l=c := (mem_filter.mp hl).2
    rw [G.vert,G.suffix e,G.suffix r,G.suffix2 p e,G.suffix2 p r]
    linear_combination 625*Torus.Five.digits (q l r) - 625*Torus.Five.digits (q k e)

noncomputable def room (c i : K) : Finset K := by
  classical
  exact univ.filter (fun s => ∀ y ∈ G.batch c i, Outside T y 3 s)

theorem mem_room : s ∈ G.room c i ↔ ∀ y ∈ G.batch c i, Outside T y 3 s := by
  classical
  simp [room]

theorem room_sub (p : G.Uniform c i b) (q : G.Fifth c b i z) :
    G.room c i ⊆ (G.finalSlice p q).free := by
  intro t ht
  apply ((G.finalSlice p q).mem_free t).mpr
  intro k hk
  exact G.mem_room.mp ht _ (mem_image.mpr ⟨k,hk,rfl⟩)

theorem room_limits (ht : Valid T) (p : G.Uniform c i b)
    (size : 3 ≤ G.mass c i) (num : 6 ≤ G.mass c i+(G.slants c).card) :
    (G.room c i).card ≤ 2 ∧ (4 ≤ G.mass c i → (G.room c i).card ≤ 1) := by
  obtain ⟨_,q⟩ := G.fifth_at ht p (by omega) num
  have bound := card_le_card (G.room_sub p q)
  exact ⟨bound.trans ((G.finalSlice p q).limit ht size),
    fun big => bound.trans ((G.finalSlice p q).four_limit ht big)⟩

theorem in_room {R : Stack T} (p : R.row i=G.batch c i)
    (ji : j ≠ i) (size : 0 < (R.row j).card) : sec R.c i j ∈ G.room c i := by
  obtain ⟨y,hy⟩ := card_pos.mp size
  apply G.mem_room.mpr
  intro u hu
  rw [← p] at hu
  exact R.cross ji hu hy

#print axioms room_limits
end Torus.Five.Profile.Band
