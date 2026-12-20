import TorusFiveRecount
import TorusFiveSharedFew

/-! The two large values supplied by the row check have the exact
    conditional bounds needed for the common-pair argument. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}
open Test
variable {A h u : K}

theorem uncrowded (an : A ≠ 0) (b c h : K) (few : G.few (c+A*h)) :
    ¬ crowdedV (G.colCode b c A h) := by
  unfold crowdedV
  rw [G.col_count an,G.col_count an]
  unfold Band.few triples quads at few
  omega

theorem many_each (an : A ≠ 0) (b c h : K) (big : numAt (G.colCode b c A h) 2=5) :
    G.deep (c+A*h) := by
  rw [G.col_count an] at big
  have eq := eq_of_subset_of_card_le (subset_univ
    (univ.filter (fun i => 2 ≤ G.mass (c+A*h) i))) (by rw [big,card_univ,ZMod.card])
  intro i
  have e := mem_univ i
  exact (mem_filter.mp (eq.symm ▸ e : i ∈ univ.filter (fun j => 2 ≤ G.mass (c+A*h) j))).2

theorem certify (an : A ≠ 0) (ne : h ≠ u)
    (win : goodPair (G.colCode b c A h) (G.colCode b c A u)) :
    G.success (c+A*h) (c+A*u) := by
  obtain ⟨p,q,z⟩ := win
  rw [G.col_total an] at p q
  refine ⟨(Test.shift c A an).injective.ne ne,p,q,?_⟩
  intro a d
  have both := (z.resolve_left (G.uncrowded an b c h a)).resolve_left (G.uncrowded an b c u d)
  exact ⟨G.many_each an b c h both.1,G.many_each an b c u both.2⟩

#print axioms certify
end Torus.Five.Profile.Band

namespace Torus.Five.Profile.Sheet
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Sheet T) {x y i j k c h s : K} {u v : I}

theorem succeeds (ht : Valid T) (x : K) : ∃ h l, (P.block x).success h l := by
  obtain ⟨i,c,big⟩ := (P.block x).repeated ht
  obtain ⟨k,e⟩ := P.different ht x c i
  obtain ⟨h,l,d,w⟩ := (P.block x).winning ht (fun i u => P.at_most_four ht x u i)
    (P.limit17 ht x) i c big e
  exact ⟨_,_,(P.block x).certify (sub_ne_zero.mpr e) d w⟩

#print axioms succeeds
end Torus.Five.Profile.Sheet
