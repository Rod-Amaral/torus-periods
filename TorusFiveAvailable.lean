import TorusFivePeers

/-! Each block in a pair has at most two colors in the fourth digit. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {G H : Band T 1} {i c : K}

def colors (G : Band T 1) := univ.biUnion (fun i => univ.image (G.val i))
theorem color (G : Band T 1) (i k : K) : G.val i k ∈ G.colors :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨k,mem_univ _,rfl⟩⟩

noncomputable def avail (G : Band T 1) (i c : K) : Finset K := by
  classical
  exact univ.filter (fun s => ∀ k, G.val i k=c → Outside T (G.idx i k) 3 s)

theorem mem_avail {s : K} :
    s ∈ G.avail i c ↔ ∀ k, G.val i k=c → Outside T (G.idx i k) 3 s := by
  classical
  simp [avail]

theorem limit_avail (ht : Valid T) (w : ∀ j, ∃ l, G.val j l ≠ c)
    (rich : 3 ≤ (fiber (G.val i) c).card) : (G.avail i c).card ≤ 2 := by
  let S := fiber (G.val i) c
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) rich)
  let W := fun k => (G.tail i c k-G.tail i c x)/5
  have P (k : K) (hk : k ∈ S) : 5*W k = G.tail i c k-G.tail i c x := by
    apply Int.mul_ediv_cancel'
    apply five_dvd
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (G.tail_fixed ht w rich k (mem_filter.mp hk).2 x (mem_filter.mp hx).2)
  let L : Slice T 3 S := {
    le := le_rfl
    idx := G.idx i
    inj := G.inj i
    Z := W
    dx := G.horiz i
    dy := fun k hk l hl => by
      have a : G.val i k=c := (mem_filter.mp hk).2
      have b : G.val i l=c := (mem_filter.mp hl).2
      rw [G.vert,G.suffix a,G.suffix b]
      linear_combination 625*P k hk-625*P l hl
  }
  apply le_trans _ (L.limit ht rich)
  apply card_le_card
  intro s hs
  rw [L.mem_free]
  exact fun k hk => mem_avail.mp hs k (mem_filter.mp hk).2

def across (G H : Band T 1) (c : K) := H.colors.image (G.direction H c)

theorem Peer.reaches (p : Peer G H) (i c : K) : G.across H c ⊆ G.avail i c := by
  intro s hs
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
  obtain ⟨l,_,rfl⟩ := mem_image.mp hj
  exact mem_avail.mpr fun _ h => p.out h j l

theorem Peer.size (p : Peer G H) (c : K) : (G.across H c).card = H.colors.card := by
  apply card_image_of_injective
  intro a b eq
  have z : ((H.t:K)-G.t) ≠ 0 := sub_ne_zero.mpr p.diff
  unfold direction at eq
  have e := congrArg (fun r : K => r*((H.t:K)-G.t)) eq
  simp only [div_mul_cancel₀ _ z] at e
  exact sub_left_inj.mp e

theorem Peer.two (p : Peer G H) (ht : Valid T) : H.colors.card = 2 := by
  obtain ⟨i,c,rich⟩ := G.repeated ht
  have ub := (card_le_card (p.reaches i c)).trans (limit_avail ht (p.no_full ht c) rich)
  rw [p.size] at ub
  obtain ⟨k,hk⟩ := p.swap.no_full ht (H.val 0 0) 0
  have lo : 1 < H.colors.card := one_lt_card.mpr
    ⟨_,H.color 0 k,_,H.color 0 0,hk⟩
  omega

theorem Peer.saturated (p : Peer G H) (ht : Valid T) (rich : 3 ≤ (fiber (G.val i) c).card) :
    G.avail i c = G.across H c := by
  apply Eq.symm
  apply eq_of_subset_of_card_le (p.reaches i c)
  rw [p.size,p.two ht]
  exact limit_avail ht (p.no_full ht c) rich

#print axioms Peer.two
#print axioms Peer.saturated
end Torus.Five.Profile.Band
