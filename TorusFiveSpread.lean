import TorusFiveRigid

/-! If three rows never have multiplicities 3,2,2 at the same value,
    the slopes from a triple to all repeated values have to be distinct. -/
namespace Torus.Five.Profile.Density
open Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {n : K → K → ℕ} {p : K → K}

def crowded (n : K → K → ℕ) :=
  ∃ i j k c, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 3 ≤ n i c ∧ 2 ≤ n j c ∧ 2 ≤ n k c

def regular (n : K → K → ℕ) :=
  ∀ s, s ≠ 0 → ∀ t, Rules (fun i => n i (s*i+t))

structure Peak (n : K → K → ℕ) (p : K → K) : Prop where
  big : ∀ i, 2 ≤ n i (p i)
  top : ∀ i z, n i z ≤ n i (p i)
  extra : ∀ i, n i (p i) < 4 → ∃ z, z ≠ p i ∧ 2 ≤ n i z

theorem peak (f : K → K → K) (h : ∀ i, Clean (f i)) :
    ∃ p, Peak (fun i z => (fiber (f i) z).card) p := by
  have ok : opts.all (fun r => entries.any (fun x =>
      decide (2 ≤ r.get x) && entries.all (fun z => decide (r.get z ≤ r.get x)) &&
      (decide (4 ≤ r.get x) || entries.any (fun z => decide (z ≠ x) && decide (2 ≤ r.get z))))) = true := by
    decide +kernel
  have inc : ∀ z : K, z ∈ entries := by decide +kernel
  have row (i : K) : ∃ x, 2 ≤ (fiber (f i) x).card ∧
      (∀ z, (fiber (f i) z).card ≤ (fiber (f i) x).card) ∧
      ((fiber (f i) x).card < 4 → ∃ z, z ≠ x ∧ 2 ≤ (fiber (f i) z).card) := by
    obtain ⟨x,_,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ (in_list (h i)))
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.any_eq_true,vector_get] at e
    refine ⟨x,e.1.1,fun z => e.1.2 z (inc z),?_⟩
    intro lt
    obtain ⟨z,_,hz⟩ := e.2.resolve_left (not_le.mpr lt)
    exact ⟨z,hz⟩
  choose p b t e using row
  exact ⟨p,b,t,e⟩

def spread (n : K → K → ℕ) (p : K → K) (i j : K) : Finset K :=
  (univ.filter fun z => 2 ≤ n j z).image (fun z => (z-p i)/(j-i))

theorem total (law : regular n) (no : ¬ crowded n)
    (i : K) (hi : 3 ≤ n i (p i)) :
    ∑ j ∈ univ.erase i, (spread n p i j).card ≤ 5 := by
  have dis : (↑(univ.erase i) : Set K).PairwiseDisjoint (spread n p i) := by
    intro j hj k hk jk
    have ji := (mem_erase.mp hj).1
    have ki := (mem_erase.mp hk).1
    apply Finset.disjoint_left.mpr
    intro s sj sk
    obtain ⟨x,hx,ex⟩ := mem_image.mp sj
    obtain ⟨y,hy,ey⟩ := mem_image.mp sk
    have px : x=s*j+(p i-s*i) := by
      have q := (div_eq_iff (sub_ne_zero.mpr ji)).mp ex
      linear_combination q
    have py : y=s*k+(p i-s*i) := by
      have q := (div_eq_iff (sub_ne_zero.mpr ki)).mp ey
      linear_combination q
    have bx : 2 ≤ n j x := (mem_filter.mp hx).2
    have by' : 2 ≤ n k y := (mem_filter.mp hy).2
    by_cases sn : s=0
    · simp [sn] at px py
      exact no ⟨i,j,k,p i,ji.symm,ki.symm,jk,hi,px ▸ bx,py ▸ by'⟩
    rw [px] at bx
    rw [py] at by'
    have h0 : 3 ≤ n i (s*i+(p i-s*i)) := by simpa using hi
    have r := (law s sn (p i-s*i)).three i j k ji.symm ki.symm jk
      (by omega) (by omega) (by omega)
    omega
  rw [← card_biUnion dis]
  exact (card_le_card (subset_univ _)).trans (by rw [card_univ,ZMod.card])

#print axioms peak
#print axioms total
end Torus.Five.Profile.Density
