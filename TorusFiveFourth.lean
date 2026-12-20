import TorusFiveWeighted

/-! Several sufficiently large cells with the same third digit
    have a common fourth digit when enough slopes are occupied. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

theorem weighted_graph (ht : Valid T) {S : Finset K} {f : K → K}
    (size : ∀ i ∈ S, 3 ≤ G.mass c i) (fixed : ∀ i ∈ S, G.Uniform c i (f i)) :
    Partial S (G.slants c) f := by
  refine ⟨G.slant_nz c,?_,?_⟩
  · intro i hi j hj ij s hs e
    have := G.weighted_pair ht hs ij (fixed i hi) (fixed j hj) e
    have := size i hi
    have := size j hj
    omega
  intro i hi j hj k hk ji ki e
  have ij : i ≠ j := by rintro rfl;exact ji rfl
  have ik : i ≠ k := by rintro rfl;exact ki rfl
  by_contra jk
  let s := (f j-f i)/(j-i)
  let t := f i-s*i
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr ji) (sub_ne_zero.mpr ij.symm)
  have E : s*(j-i)=f j-f i := div_mul_cancel₀ _ (sub_ne_zero.mpr ij.symm)
  have D : s*(k-i)=f k-f i := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ij.symm)
    rw [mul_right_comm,E,e]
  have u := fixed i hi
  have v := fixed j hj
  have w := fixed k hk
  rw [show f i=s*i+t by unfold t;ring] at u
  rw [show f j=s*j+t by unfold t;linear_combination -E] at v
  rw [show f k=s*k+t by unfold t;linear_combination -D] at w
  have p := size i hi
  have q := size j hj
  have r := size k hk
  have := G.weighted_three ht sn ij ik jk (by omega) (by omega) (by omega) u v w
  omega

theorem same_fourth (ht : Valid T) {S : Finset K} (w : ∀ i, ∃ l, G.val i l ≠ c)
    (size : ∀ i ∈ S, 3 ≤ G.mass c i) (num : 6 ≤ S.card+(G.slants c).card)
    (occ : S.Nonempty) : ∃ b, ∀ i ∈ S, G.Uniform c i b := by
  have pick (i : K) : ∃ b, i ∈ S → G.Uniform c i b := by
    by_cases h : i ∈ S
    · obtain ⟨b,hb⟩ := G.uniform_at ht w (size i h)
      exact ⟨b,fun _ => hb⟩
    exact ⟨0,fun hi => (h hi).elim⟩
  choose f hf using pick
  obtain ⟨r,hr⟩ := occ
  refine ⟨f r,fun i hi => ?_⟩
  rw [(G.weighted_graph ht size hf).fixed num r hr i hi]
  exact hf i hi

#print axioms same_fourth
end Torus.Five.Profile.Band
