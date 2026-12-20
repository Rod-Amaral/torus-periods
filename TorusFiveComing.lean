import TorusFiveInside

/-! Any two different rows with four fixed output digits must each
    have a varying fifth digit. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {a : ℤ} (G : Cluster T 3 a) {i j k c : K}

theorem varies (ht : Valid T) (hi : i ∈ G.rows) (hj : j ∈ G.rows)
    (ji : j ≠ i) (c : K) : ∃ k, G.val i k ≠ c := by
  by_contra! h
  have dv (k : K) := five_dvd (G.Z i k-rep c) (by
    rw [Int.cast_sub,cast_rep]
    exact sub_eq_zero.mpr (h k))
  choose W w using dv
  let R : Terminal T := {
    idx := G.idx i
    W := W
    dx := G.horiz i
    dy := fun k l => by
      rw [G.vert hi]
      linear_combination 625*w l - 625*w k
  }
  let s := (G.val j 0 - c)/(j-i)
  apply R.no_outside ht (s:=s)
  intro k
  apply G.another (l:=0) hi hj ji
  rw [h]
  unfold s
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ji)]
  ring

theorem at_most_four (ht : Valid T) (hi : i ∈ G.rows) (hj : j ∈ G.rows)
    (ji : j ≠ i) (c : K) : (fiber (G.val i) c).card ≤ 4 := by
  obtain ⟨k,ne⟩ := G.varies ht hi hj ji c
  have sub : fiber (G.val i) c ⊆ rest k := by
    intro x hx
    rw [mem_rest]
    rintro rfl
    exact ne (mem_filter.mp hx).2
  exact (card_le_card sub).trans (by rw [rest,card_erase_of_mem (mem_univ _),card_univ,ZMod.card])

theorem coming (hi : i ∈ G.rows) (hj : j ∈ G.rows) (ji : j ≠ i)
    (s : K) (m : 0 < (fiber (G.val j) (c+s*(j-i))).card) :
    s ∈ (G.slice hi c).free := by
  obtain ⟨l,hl⟩ := card_pos.mp m
  rw [Slice.mem_free]
  intro x hx
  have h : G.val i x=c := (mem_filter.mp hx).2
  apply G.another (l:=l) hi hj ji
  rw [h]
  exact (mem_filter.mp hl).2

#print axioms varies
#print axioms coming
end Torus.Five.Profile.Cluster
