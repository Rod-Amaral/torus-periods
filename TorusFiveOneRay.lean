import TorusFiveIsolated

/-! A five-entry cell isolated from all other rows forces
    every other row of the block to be constant as well. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

theorem one_ray (ht : Valid T) (all : ∀ k, G.val i k=c) (sn : s ≠ 0)
    (ji : j ≠ i) (ki : k ≠ i) {r : K} (a : G.val j l=c+s*(j-i))
    (d : G.val k r=c+s*(k-i)) : j=k := by
  let t := c-s*i
  let m := fun u => (fiber (G.val u) (s*u+t)).card
  have full : fiber (G.val i) (s*i+t)=univ := by
    refine eq_univ_of_forall (fun u => mem_filter.mpr ⟨mem_univ _,?_⟩)
    rw [all];unfold t;ring
  have p : m i=5 := by unfold m;rw [full,card_univ,ZMod.card]
  have q : 0 < m j := card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,by rw [a];unfold t;ring⟩⟩
  have w : 0 < m k := card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,by rw [d];unfold t;ring⟩⟩
  have R : Rules m := G.counts ht s t (Or.inl sn)
  by_contra jk
  have := R.three i j k ji.symm ki.symm jk (by omega) q w
  omega

theorem single_values (ht : Valid T) (all : ∀ k, G.val i k=c)
    (away : ∀ j, j ≠ i → ∀ k, G.val j k ≠ c) :
    ∀ j k, G.val j k=G.val j 0 := by
  let f (j : K) := (G.val j 0-c)/(j-i)
  have zero : f i=0 := by simp [f]
  have nz (j : K) (ji : j ≠ i) : f j ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (away j ji 0)) (sub_ne_zero.mpr ji)
  have E (j : K) (ji : j ≠ i) : G.val j 0=c+f j*(j-i) := by
    unfold f
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ji)]
    ring
  have inj : Function.Injective f := by
    intro j k e
    by_cases ji : j=i
    · by_contra! ne
      subst j
      exact nz k ne.symm (e.symm.trans zero)
    by_cases ki : k=i
    · exact (nz j ji (e.trans (ki ▸ zero))).elim
    exact G.one_ray ht all (nz j ji) ji ki (E j ji) (r:=0) (by rw [e];exact E k ki)
  intro j k
  by_cases ji : j=i
  · rw [ji,all,all]
  let s := (G.val j k-c)/(j-i)
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr (away j ji k)) (sub_ne_zero.mpr ji)
  have a : G.val j k=c+s*(j-i) := by
    unfold s
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ji)]
    ring
  obtain ⟨u,hu⟩ := Finite.injective_iff_surjective.mp inj s
  have ui : u ≠ i := fun r => sn (hu.symm.trans (by rw [r,zero]))
  have q : G.val u 0=c+s*(u-i) := by rw [← hu];exact E u ui
  have e := G.one_ray ht all sn ji ui a q
  rw [e] at a
  rw [e,a,q]

#print axioms single_values
end Torus.Five.Profile.Band
