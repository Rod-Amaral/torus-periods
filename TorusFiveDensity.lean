import TorusFivePacked

/-! Any nonconstant rows admitting a triple force another value with
    multiplicity at least 3, 2 and 2 in three distinct rows. -/
namespace Torus.Five.Profile.Density
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {n : K → K → ℕ} {p : K → K} {i j k v : K}

theorem distinct (mid : i+k=2*j) (ne : i ≠ k) : i ≠ j ∧ j ≠ k := by
  constructor
  · intro e
    apply ne
    linear_combination 2*e-mid
  intro e
  apply ne
  linear_combination mid+2*e

theorem slanted (law : regular n) (mid : i+k=2*j) (ne : i ≠ k)
    {x y z : K} (a : 0 < n i x) (b : 0 < n j y) (c : 0 < n k z)
    (many : 6 < n i x+n j y+n k z) : allowed x y z := by
  by_cases xy : x=y
  · exact Or.inl xy
  right
  intro e
  obtain ⟨ij,jk⟩ := distinct mid ne
  let s := (y-x)/(j-i)
  let t := x-s*i
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm xy)) (sub_ne_zero.mpr ij.symm)
  have q : s*(j-i)=y-x := div_mul_cancel₀ _ (sub_ne_zero.mpr ij.symm)
  have X : s*i+t=x := by unfold t;ring
  have Y : s*j+t=y := by unfold t;linear_combination q
  have Z : s*k+t=z := by unfold t;linear_combination 2*q+s*mid-e
  have r := (law s sn t).three i j k ij ne jk (by rwa [X]) (by rwa [Y]) (by rwa [Z])
  rw [X,Y,Z] at r
  exact many.not_ge r

theorem conflict (h : Peak n p) (law : regular n) (no : ¬ crowded n)
    (hv : 3 ≤ n v (p v)) (alt : ∀ i, ∃ z, z ≠ p i ∧ 0 < n i z) : False := by
  have high (i j : K) (ij : i ≠ j) : 6 ≤ n i (p i)+n j (p j) := by
    have := four h law no hv ij
    have := h.big i
    have := h.big j
    omega
  apply anchored p
  · intro i j k mid ne e
    obtain ⟨ij,jk⟩ := distinct mid ne
    have a := h.big i
    have b := h.big j
    have c := h.big k
    have := high i j ij
    have x := (slanted law mid ne (x:=p i) (y:=p j) (z:=p k)
      (by omega) (by omega) (by omega) (by omega)).resolve_right (fun g => g e)
    have y : p k=p j := by linear_combination e-x
    rw [y] at c
    rcases four h law no hv ij with r|r
    · rw [x] at r
      exact no ⟨i,j,k,p j,ij,ne,jk,by omega,b,c⟩
    rw [x] at a
    exact no ⟨j,i,k,p j,ij.symm,jk,ne,by omega,a,c⟩
  intro t
  obtain ⟨z,nz,pos⟩ := alt t
  let g (i : K) := if i=t then z else p i
  have same (i : K) (it : i ≠ t) : g i = p i := ite_eq_right it
  have has (i : K) : 0 < n i (g i) := by
    by_cases it : i=t
    · simpa [g,it] using pos
    rw [same i it]
    exact lt_of_lt_of_le (by decide : 0<2) (h.big i)
  refine ⟨g,?_,by simpa [g] using nz,same⟩
  intro i j k mid ne
  obtain ⟨ij,jk⟩ := distinct mid ne
  apply slanted law mid ne (has i) (has j) (has k)
  by_cases it : i=t
  · subst t
    rw [same j ij.symm,same k ne.symm]
    have := high j k jk
    have := has i
    omega
  rw [same i it]
  by_cases jt : j=t
  · subst t
    rw [same k jk.symm]
    have := high i k ne
    have := has j
    omega
  rw [same j jt]
  have := high i j ij
  have := has k
  omega

theorem force {f : K → K → K} (cle : ∀ i, Clean (f i))
    (law : regular (fun i z => (fiber (f i) z).card))
    (varies : ∀ i z, ∃ k, f i k ≠ z)
    (rich : ∃ i z, 3 ≤ (fiber (f i) z).card) :
    crowded (fun i z => (fiber (f i) z).card) := by
  obtain ⟨p,h⟩ := peak f cle
  obtain ⟨i,z,r⟩ := rich
  by_contra no
  apply conflict h law no (r.trans (h.top i z))
  intro j
  obtain ⟨k,ne⟩ := varies j (p j)
  exact ⟨f j k,ne,card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩

#print axioms force
end Torus.Five.Profile.Density
