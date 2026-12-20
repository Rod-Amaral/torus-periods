import TorusFiveIdentical
import TorusFiveExternal

/-! A partner in another block forces the five rows to have identical frequencies. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {n : ℕ} (G : Band T n) {y : I} {v : ℤ}

theorem same_counts (ht : Valid T) (h : G.From y v) :
    ∃ b c, 3 ≤ (fiber (G.val b) c).card ∧
      ∀ j z, (fiber (G.val j) z).card = (fiber (G.val b) z).card := by
  obtain ⟨s,sn,lim⟩ := G.slope_bound ht h
  obtain ⟨b,c,hc⟩ := G.repeated ht
  exact ⟨b,c,hc,identical (G.clean ht) (fun r rn z => G.counts ht r z (Or.inl rn))
    sn lim b c hc⟩

theorem locked (ht : Valid T) (h : G.From y v) :
    (∃ c, ∀ i k, G.val i k=c) ∨ ∃ c, (∀ i, 3 ≤ (fiber (G.val i) c).card) ∧
      ∀ i k l, G.val i k = c → G.val i l = c → G.Z i k ≡ G.Z i l [ZMOD 25] := by
  obtain ⟨b,c,rich,e⟩ := G.same_counts ht h
  by_cases opt : ∀ i k, G.val i k=c
  · exact Or.inl ⟨c,opt⟩
  push Not at opt
  obtain ⟨j,r,jr⟩ := opt
  let a := G.val j r
  have every (u : K) : ∃ t, G.val u t=a := by
    have eq : (fiber (G.val u) a).card = (fiber (G.val j) a).card := (e u a).trans (e j a).symm
    have p : 0 < (fiber (G.val u) a).card := by
      rw [eq]
      exact card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    obtain ⟨t,ht⟩ := card_pos.mp p
    exact ⟨t,(mem_filter.mp ht).2⟩
  refine Or.inr ⟨c,fun i => by rw [e];exact rich,?_⟩
  intro i k l hk hl
  have all (s : K) (sn : s ≠ 0) : Outside T (G.idx i k) (n+1) s := by
    let u := i+(a-c)/s
    have ne : u ≠ i := by
      unfold u
      simpa using div_ne_zero (sub_ne_zero.mpr jr) sn
    obtain ⟨t,he⟩ := every u
    apply G.another (l:=t) ne
    rw [he,hk]
    unfold u
    rw [add_sub_cancel_left,mul_div_cancel₀ _ sn]
    ring
  obtain ⟨z,hz⟩ := five_dvd (G.Z i l-G.Z i k) (by
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (hl.trans hk.symm))
  have dy : ((T (G.idx i l)).val:ℤ)-(T (G.idx i k)).val = 5^(n+1+2)*z := by
    rw [G.vert,hz]
    ring
  obtain ⟨d,hd⟩ := five_dvd z (lock ht (by have := G.le;omega) all (G.horiz i k l) dy)
  exact Int.modEq_iff_dvd.mpr ⟨d,by omega⟩

#print axioms same_counts
#print axioms locked
end Torus.Five.Profile.Band
