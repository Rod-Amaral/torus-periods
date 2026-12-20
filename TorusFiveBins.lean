import TorusFivePairBound
import TorusFiveLimited

/-! Any two varying rows must use at least three projected values
    when the opposite block has two different projected values. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a : ℤ} {G H : Cluster T d a} {i j s : K}

def varying (G : Cluster T d a) (i : K) := ∀ c, ∃ k, G.val i k ≠ c

theorem mem (hi : i ∈ G.rows) (s k : K) : G.val i k-s*i ∈ G.buckets s :=
  mem_buckets.mpr ⟨i,hi,k,by ring⟩

theorem two (hi : i ∈ G.rows) (f : G.varying i) (s : K) : 2 ≤ (G.buckets s).card := by
  obtain ⟨k,hk⟩ := f (G.val i 0)
  exact one_lt_card.mpr ⟨_,mem hi s k,_,mem hi s 0,fun e => hk (sub_left_inj.mp e)⟩

def pile (G : Cluster T d a) (s i z : K) := (fiber (G.val i) (s*i+z)).card

theorem five (hi : i ∈ G.rows) (s : K) : ∑ z ∈ G.buckets s, G.pile s i z = 5 := by
  have maps : Set.MapsTo (fun k => G.val i k-s*i) (univ : Finset K) (G.buckets s) :=
    fun k _ => mem hi s k
  have e := card_eq_sum_card_fiberwise maps
  rw [card_univ,ZMod.card] at e
  simpa only [pile,fiber,sub_eq_iff_eq_add'] using e.symm

theorem both (hi : i ∈ G.rows) (f : G.varying i)
    (small : (G.buckets s).card ≤ 2) (z : K) (hz : z ∈ G.buckets s) :
    0 < G.pile s i z := by
  obtain ⟨k,hk⟩ := f (G.val i 0)
  have ne : G.val i k-s*i ≠ G.val i 0-s*i := fun e => hk (sub_left_inj.mp e)
  have eq : ({G.val i k-s*i,G.val i 0-s*i}:Finset K) = G.buckets s := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_pair ne];exact small)
    exact insert_subset (mem hi _ _) (singleton_subset_iff.mpr (mem hi _ _))
  rw [← eq,mem_insert,mem_singleton] at hz
  apply card_pos.mpr
  rcases hz with rfl|rfl
  · exact ⟨k,mem_filter.mpr ⟨mem_univ _,by ring⟩⟩
  exact ⟨0,mem_filter.mpr ⟨mem_univ _,by ring⟩⟩

theorem Join.three (p : Join G H s) (ht : Valid T)
    (hi : i ∈ G.rows) (hj : j ∈ G.rows) (ij : i ≠ j) (fi : G.varying i) (fj : G.varying j)
    (many : 2 ≤ (H.buckets s).card) : 3 ≤ (G.buckets s).card := by
  by_contra! h
  have occ : (H.buckets s).Nonempty := card_pos.mp (by omega)
  have ub : ∑ z ∈ G.buckets s, (G.pile s i z+G.pile s j z) ≤ ∑ _ ∈ G.buckets s, (4:ℕ) := by
    apply sum_le_sum
    intro z hz
    have q := p.pair_bound (z:=z) ht hi hj ij occ (both hi fi (by omega) z hz) (both hj fj (by omega) z hz)
    unfold pile
    omega
  rw [sum_add_distrib,five hi,five hj,sum_const,smul_eq_mul] at ub
  omega

#print axioms Join.three
end Torus.Five.Profile.Cluster
