import TorusFiveComing

/-! A triple would leave two directions for ten entries. Each of the two
    directions can carry at most four of those entries. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {a : ℤ} (G : Cluster T 3 a) {i j k : K}

theorem limited (ht : Valid T) (hi : i ∈ G.rows) (hj : j ∈ G.rows) (hk : k ∈ G.rows)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (c : K) :
    (fiber (G.val i) c).card ≤ 2 := by
  by_contra! h
  let m := fun (s u : K) => (fiber (G.val u) (c+s*(u-i))).card
  let S := (G.slice hi c).free
  have cap (s : K) : m s j+m s k ≤ 4 := by
    have ubj : m s j ≤ 4 := G.at_most_four ht hj hi ij _
    have ubk : m s k ≤ 4 := G.at_most_four ht hk hi ik _
    by_cases q : 0 < m s j ∧ 0 < m s k
    · have value (u : K) (hu : u ∈ G.rows) : G.weight s (c-s*i) u = m s u := by
        rw [weight,ite_eq_left hu,show s*u+(c-s*i)=c+s*(u-i) by ring]
      have r := (G.rule ht s (c-s*i) (Or.inr rfl)).three i j k ij ik jk
      rw [value i hi,value j hj,value k hk] at r
      have rich : 3 ≤ m s i := by simpa [m] using (show 3 ≤ (fiber (G.val i) c).card from h)
      have := r (by omega) q.1 q.2
      omega
    omega
  have ub : ∑ s ∈ S, (m s j+m s k) ≤ 8 := by
    apply le_trans (sum_le_sum (fun s _ => cap s))
    rw [sum_const,smul_eq_mul]
    have := (G.slice hi c).limit ht h
    change S.card*4 ≤ 8
    unfold S
    omega
  have w : ∑ s ∈ S, (m s j+m s k) = ∑ s, (m s j+m s k) := by
    apply sum_subset (subset_univ _)
    intro s _ no
    have x : m s j=0 := Nat.eq_zero_of_not_pos fun p => no (G.coming hi hj ij.symm s p)
    have y : m s k=0 := Nat.eq_zero_of_not_pos fun p => no (G.coming hi hk ik.symm s p)
    rw [x,y,zero_add]
  have j5 : ∑ s, m s j = 5 := mass _ _ _ (sub_ne_zero.mpr ij.symm)
  have k5 : ∑ s, m s k = 5 := mass _ _ _ (sub_ne_zero.mpr ik.symm)
  rw [w,sum_add_distrib,j5,k5] at ub
  omega

#print axioms limited
end Torus.Five.Profile.Cluster
