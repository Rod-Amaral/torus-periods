import TorusFiveProduct

/-! Three and four column bounds on a projected subset of the affine plane. -/
namespace Torus.Five
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev Plane := K → Finset K

def Arc (P : Plane) :=
  ∀ x y z, y ≠ x → z ≠ x → ∀ r ∈ P x, ∀ b ∈ P y, ∀ c ∈ P z,
    (b-r)/(y-x) = (c-r)/(z-x) → y = z

variable {P : Plane} {x y z u : K}

def scale (s : K) (A : Finset K) := A.image fun a => s*a

theorem scale_card {s : K} (hs : s ≠ 0) (A : Finset K) : (scale s A).card = A.card :=
  card_image_of_injective A (fun _ _ h => mul_left_cancel₀ hs h)

theorem Arc.three (h : Arc P) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : (P x).Nonempty) (hy : (P y).Nonempty) (hz : (P z).Nonempty) :
    (P x).card+(P y).card+(P z).card ≤ 6 := by
  have H : Avoid (scale (y-z) (P x)) (scale (z-x) (P y)) (scale (x-y) (P z)) := by
    intro a ha b hb c hc eq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
    apply yz (h x y z xy.symm xz.symm r hr s hs t ht ?_)
    rw [div_eq_div_iff (sub_ne_zero.mpr xy.symm) (sub_ne_zero.mpr xz.symm)]
    linear_combination eq
  have r := three_bound H (card_pos.mpr (hx.image _)) (card_pos.mpr (hy.image _))
    (card_pos.mpr (hz.image _))
  rwa [scale_card (sub_ne_zero.mpr yz),scale_card (sub_ne_zero.mpr xz.symm),
    scale_card (sub_ne_zero.mpr xy)] at r

def directions (P : Plane) (x r y : K) :=
  (P y).image fun b => (b-r)/(y-x)

theorem direction_count (P : Plane) (yx : y ≠ x) (r : K) :
    (directions P x r y).card = (P y).card := by
  apply card_image_of_injective
  intro a b e
  have q := congrArg (· * (y-x)) e
  simp only [div_mul_cancel₀ _ (sub_ne_zero.mpr yx)] at q
  exact sub_left_inj.mp q

theorem Arc.four (h : Arc P) (xy : x ≠ y) (xz : x ≠ z) (xu : x ≠ u)
    (yz : y ≠ z) (yu : y ≠ u) (zu : z ≠ u) (hx : (P x).Nonempty) :
    (P y).card+(P z).card+(P u).card ≤ 5 := by
  obtain ⟨r,hr⟩ := hx
  let S := directions P x r
  have dis (a b : K) (na : x ≠ a) (nb : x ≠ b) (ab : a ≠ b) : Disjoint (S a) (S b) := by
    apply disjoint_left.mpr
    intro s ha hb
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
    obtain ⟨m,hm,e⟩ := mem_image.mp hb
    exact ab (h _ _ _ na.symm nb.symm r hr l hl m hm e.symm)
  have size := card_le_card (subset_univ (S y ∪ S z ∪ S u))
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨dis y u xy xu yu, dis z u xz xu zu⟩),card_union_of_disjoint (dis y z xy xz yz),
    card_univ,ZMod.card] at size
  unfold S at size
  rwa [direction_count P xy.symm,direction_count P xz.symm,direction_count P xu.symm] at size

#print axioms Arc.three
#print axioms Arc.four
end Torus.Five
