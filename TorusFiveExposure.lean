import TorusFiveSeen

/-! A repeated color must see enough external directions inside the block. -/
namespace Torus.Five.Profile.Test
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → K → K} {b c : K}

theorem three_seen (cle : ∀ i, Clean (f i))
    (ok : ∀ s, s ≠ 0 → ∀ t, Rules (Counts f s t)) (w : ∀ i, ∃ k, f i k ≠ c)
    (mass : (fiber (f b) c).card = 3) : 3 ≤ (directions f b c).card := by
  obtain ⟨s,hs,_⟩ := more (b:=b) w (b+1) (by simp)
  have sn := (member.mp hs).1
  obtain ⟨t,ht,ne⟩ : ∃ t ∈ directions f b c, t ≠ s := by
    by_contra! h
    exact no_two cle ok w mass sn sn (fun r hr => Or.inl (h r hr))
  have tn := (member.mp ht).1
  obtain ⟨r,hr,rs,rt⟩ : ∃ r ∈ directions f b c, r ≠ s ∧ r ≠ t := by
    by_contra! h
    exact no_two cle ok w mass sn tn
      (fun r hr => or_iff_not_imp_left.mpr (h r hr))
  have sub : ({s,t,r}:Finset K) ⊆ directions f b c := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have e := card_le_card sub
  simpa [ne.symm,rs.symm,rt.symm] using e

theorem two_seen (ok : ∀ s, s ≠ 0 → ∀ t, Rules (Counts f s t))
    (w : ∀ i, ∃ k, f i k ≠ c) (mass : 3 ≤ (fiber (f b) c).card) :
    2 ≤ (directions f b c).card := by
  obtain ⟨s,hs,_⟩ := more (b:=b) w (b+1) (by simp)
  have sn := (member.mp hs).1
  by_contra! h
  let m := Counts f s (c-s*b)
  have rich : 3 ≤ m b := by simpa [m,Counts] using mass
  have pos (j : K) (jn : j ≠ 0) : 0 < m (b+j) := by
    obtain ⟨r,hr,k,e⟩ := more (b:=b) w (b+j) (by simpa using jn)
    have eq := card_le_one.mp (show (directions f b c).card ≤ 1 by omega) r hr s hs
    exact card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,by rw [e,eq];ring⟩⟩
  have ne (j k : K) (e : j ≠ k) : b+j ≠ b+k := by simpa using e
  have bound := (ok s sn (c-s*b)).two (b+1) (b+2) (b+3) b (ne _ _ (by decide))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (by simp) (by simp;decide) (by simp;decide)
    (pos 1 (by decide)) (pos 2 (by decide)) (pos 3 (by decide))
  exact (by omega : ¬ m b ≤ 2) bound

theorem enough (cle : ∀ i, Clean (f i))
    (ok : ∀ s, s ≠ 0 → ∀ t, Rules (Counts f s t)) (w : ∀ i, ∃ k, f i k ≠ c)
    (mass : 3 ≤ (fiber (f b) c).card) :
    6 ≤ (fiber (f b) c).card + (directions f b c).card := by
  by_cases e : (fiber (f b) c).card=3
  · have := three_seen cle ok w e
    omega
  have := two_seen ok w mass
  omega

#print axioms enough
end Torus.Five.Profile.Test
