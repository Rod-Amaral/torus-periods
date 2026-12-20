import TorusFiveTriangle
import TorusFivePrefix

/-! No two different input residue classes can share the same constant three output digits. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {x u : K} {a : ℤ}

namespace Band
variable {G H : Band T 1}

theorem Peer.impossible (p : Peer G H) (ht : Valid T) : False := by
  obtain ⟨c,d,_,eq⟩ := card_eq_two.mp (p.swap.two ht)
  let R (v : K) := univ.filter (fun i => 3 ≤ (fiber (G.val i) v).card)
  have size (S U : Finset K) (all : ∀ i, i ∈ S ∪ U) : 5 ≤ S.card+U.card := by
    have ub := card_union_le S U
    rwa [eq_univ_of_forall all,card_univ,ZMod.card] at ub
  have more : 5 ≤ (R c).card + (R d).card := by
    apply size
    intro i
    have many : 5 ≤ (fiber (G.val i) c).card+(fiber (G.val i) d).card := by
      apply size
      intro k
      have h := G.color i k
      rw [eq] at h
      simpa [fiber] using h
    simp only [R,mem_union,mem_filter,mem_univ,true_and]
    omega
  have a : (R c).card ≤ 2 := p.limit ht c
  have b : (R d).card ≤ 2 := p.limit ht d
  omega

end Band

theorem unique125 (ht : Valid T) (h : same T 1 x a) (low : same T 0 u a) : u=x := by
  by_contra ne
  have other : same T 1 u a := fun i k => propagate125 ht h _ (low i k)
  have p : Band.Peer (sectionOf h (by decide)) (sectionOf other (by decide)) :=
    ⟨by change (rep u:K) ≠ rep x;simpa using ne,rfl⟩
  exact p.impossible ht

#print axioms Band.Peer.impossible
#print axioms unique125
end Torus.Five.Profile
