import TorusFiveParabolaOverlap

namespace Torus.Parabola
open Finset
variable {p : ℕ} [Fact p.Prime] {f g : ZMod p → ZMod p}

def doubled (S : Finset (ZMod p)) (f g : ZMod p → ZMod p) :=
  S.image (pt f) ∪ S.image (pt g)

theorem pair_bound (odd : 2<p) (arc : Arc (graph f)) {S : Finset (ZMod p)}
    (sep : ∀ i∈S, f i≠g i) (free : Arc (doubled S f g)) (limit : 2*S.card≤p+1) :
    5*S.card ≤ 2*p+6 := by
  by_cases many : 2≤S.card
  · have dis : Disjoint (S.image (pt f)) (S.image (pt g)) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,e⟩ := mem_image.mp hy
      have eq : j=i := congrArg Prod.fst e
      subst j
      exact sep i hi (congrArg Prod.snd e.symm)
    have cardB : (doubled S f g).card=2*S.card := by
      rw [doubled,card_union_of_disjoint dis,card_image_of_injective _ (inj f),
        card_image_of_injective _ (inj g),two_mul]
    have eq : graph f ∩ doubled S f g=S.image (pt f) := by
      ext x
      constructor
      · intro hx
        obtain ⟨ha,hb⟩ := mem_inter.mp hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        rcases mem_union.mp hb with hi|hi
        · exact hi
        obtain ⟨j,hj,e⟩ := mem_image.mp hi
        have h : j=i := congrArg Prod.fst e
        exact mem_image.mpr ⟨j,hj,congrArg (pt f) h⟩
      intro hx
      exact mem_inter.mpr ⟨image_mono (pt f) (subset_univ S) hx,mem_union_left _ hx⟩
    have common : (graph f ∩ doubled S f g).card=S.card := by
      rw [eq,card_image_of_injective _ (inj f)]
    have outside : ¬doubled S f g ⊆ graph f := by
      intro h
      rw [inter_eq_right.mpr h] at common
      omega
    have missing : ¬graph f ⊆ doubled S f g := by
      intro h
      rw [inter_eq_left.mpr h,card] at common
      omega
    have bound := overlap odd arc free (by omega) (by omega) outside missing
    omega
  omega

theorem two_choices (large : 31≤p) (arc : Arc (graph f))
    {S T : Finset (ZMod p)}
    (s : ∀ i∈S, f i≠g i) (t : ∀ i∈T, f i≠g i)
    (u : Arc (doubled S f g)) (v : Arc (doubled T f g))
    (us : 2*S.card≤p+1) (vs : 2*T.card≤p+1) :
    (S∪T).card+4 < p := by
  have a := pair_bound (by omega) arc s u us
  have b := pair_bound (by omega) arc t v vs
  have := card_union_le S T
  have hp : Nat.Prime p := Fact.out
  have no : p≠32 := by intro h;rw [h] at hp;exact (by decide : ¬Nat.Prime 32) hp
  by_cases eq : p=31
  · have hs : S.card ≤ 13 := by omega
    have ht : T.card ≤ 13 := by omega
    omega
  omega

#print axioms pair_bound
#print axioms two_choices
end Torus.Parabola
