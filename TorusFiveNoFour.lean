import TorusFiveOffers

/-! Four constant blocks cannot coexist with an exception elsewhere. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x y i j k b c : K}

theorem choose_start (S : Finset K) (size : 4 ≤ S.card)
    (pairs : ∀ i ∈ S, P.alternatives b i) :
    ∃ i ∈ S, ∀ j ∈ S, j ≠ i → ∀ h, ¬ P.along b j h := by
  by_cases opt : ∃ i ∈ S, ∃ h, P.along b i h
  · obtain ⟨i,hi,h,p⟩ := opt
    refine ⟨i,hi,?_⟩
    intro j hj ne l q
    have occ : 1 < ((S.erase i).erase j).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hj⟩),card_erase_of_mem hi]
      omega
    obtain ⟨z,hz,w,hw,zw⟩ := one_lt_card.mp occ
    obtain ⟨zj,hz⟩ := mem_erase.mp hz
    obtain ⟨zi,hz⟩ := mem_erase.mp hz
    obtain ⟨wj,hw⟩ := mem_erase.mp hw
    obtain ⟨wi,hw⟩ := mem_erase.mp hw
    exact ne (q.unique p (pairs z hz) (pairs w hw) zj wj zi wi zw)
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  exact ⟨i,hi,fun j hj _ h p => opt ⟨j,hj,h,p⟩⟩

theorem no_four (ht : Valid T) (S : Finset K) (size : 4 ≤ S.card)
    (f : ∀ i ∈ S, P.solid b i) (ne : P.F y j ≠ b) : False := by
  have pairs (i : K) (hi : i ∈ S) : P.alternatives b i := by
    obtain ⟨h,l,_,q⟩ := P.two_values ht (f i hi) ne
    exact ⟨h,l,q.diff.symm,q.found⟩
  obtain ⟨u,hu,rest⟩ := P.choose_start S size pairs
  obtain ⟨_,_,_,q⟩ := P.two_values ht (f u hu) ne
  apply q.too_many ht (S.erase u) (notMem_erase _ _) (by rw [card_erase_of_mem hu];omega)
  intro w hw
  obtain ⟨wu,hw⟩ := mem_erase.mp hw
  obtain ⟨h,l,m,p⟩ := P.two_values ht (f w hw) ne
  exact p.offers ht (by
    by_contra! h
    exact rest w hw wu _ (p.along ht h))

theorem all_solid (ht : Valid T) (f : P.solid b x) (y : K) : P.solid b y := by
  by_contra hy
  obtain ⟨j,hj⟩ := P.different (P.activity ht f hy) b
  apply P.no_four ht (univ.erase y) _ _ hj
  · rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  intro z hz
  by_contra h
  exact P.no_many ht f ⟨z,y,h,hy,(mem_erase.mp hz).1⟩

#print axioms all_solid
end Torus.Five.Profile.Board
