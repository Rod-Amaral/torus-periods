import TorusFiveWitness

/-! A single outside point controls an entire collection of rows. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {a : ℤ} {G : Cluster T 2 a} {i j s z : K} {f : K → K}

variable {y : I} {v : ℤ}

theorem fixed.avoids_point (q : G.fixed f) (ht : Valid T) (p : G.Witness y v)
    (sn : s ≠ 0) (e : (v:K)=s*((y.val:K)-G.x))
    (hi : i ∈ G.rows) (hj : j ∈ G.rows) (ij : i ≠ j) :
    f j-f i ≠ s*(j-i) := by
  intro r
  let t := f i-s*i
  obtain ⟨w,hw⟩ := p.field e t
  let V := G.field s t w
  have bound : (V.col G.x).card ≤ 5 :=
    V.cap ht (G.reg (Or.inl sn) _ _) p.diff.symm ⟨y,hw⟩
  have member (u k : K) (h : u ∈ G.rows) (m : f u=s*u+t) :
      G.idx u k ∈ V.col G.x :=
    (G.same_col h ((q _ h k).trans m) w).1
  have incl : insert (G.idx j 0) (univ.image (G.idx i)) ⊆ V.col G.x := by
    apply insert_subset (member j 0 hj (by unfold t;linear_combination r))
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact member i k hi (by unfold t;ring)
  have no : G.idx j 0 ∉ univ.image (G.idx i) := by
    intro h
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    exact G.disjoint ij hk
  have lt := (card_le_card incl).trans bound
  rw [card_insert_of_notMem no,card_image_of_injective _ (G.inj i),card_univ,ZMod.card] at lt
  omega

theorem fixed.locked_by (q : G.fixed f) (ht : Valid T) (p : G.Witness y v)
    (ne : (v:K) ≠ 0) : G.StableAt f := by
  let s := (v:K)/((y.val:K)-G.x)
  have sn : s ≠ 0 := div_ne_zero ne (sub_ne_zero.mpr p.diff)
  have e : (v:K)=s*((y.val:K)-G.x) := (div_mul_cancel₀ _ (sub_ne_zero.mpr p.diff)).symm
  exact fun _ hi => q.raise ht hi sn (p.out e hi)

theorem fixed.forbids (q : G.fixed f) (ht : Valid T) (p : G.Witness y v)
    (stable : G.StableAt f) (hi : i ∈ G.rows) : (v:K) ≠ 0 := by
  intro eq
  obtain ⟨w,hw⟩ := five_dvd v eq
  apply q.reject ht hi (stable i hi) (s:=((w:K)-f i)/((y.val:K)-G.x))
  intro k
  let u := (y.val:ℤ)-(G.idx i k).val
  have E : (u:K)=(y.val:K)-G.x := by
    unfold u
    rw [G.loc]
    simp [show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := by rw [E];exact sub_ne_zero.mpr p.diff
  have out : ¬ (25:ℤ) ∣ u := by
    rintro ⟨r,hr⟩
    exact un (by rw [hr];simp [show (25:K) = 0 by decide])
  apply cover (d:=3) (j:=0) (v:=w-G.Z i k) out (by simp [u]) _ un
  · rw [E,Int.cast_sub,div_mul_cancel₀ _ (sub_ne_zero.mpr p.diff)]
    change (w:K)-G.val i k=_
    rw [q i hi]
  rw [p.yes,G.value hi,hw]
  ring

#print axioms fixed.avoids_point
#print axioms fixed.forbids
end Torus.Five.Profile.Cluster
