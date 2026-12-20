import TorusFiveLarge

/-! No two different full blocks with the same first two output digits
    can both have the third digit fixed along every single row. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {x u : K} {a : ℤ}

theorem separate125 (ht : Valid T) (h : same T 0 x a) (p : same T 0 u a)
    (f : ∀ i k, ((T (index x i k)).val:ℤ) ≡ (T (index x i 0)).val [ZMOD 125])
    (g : ∀ i k, ((T (index u i k)).val:ℤ) ≡ (T (index u i 0)).val [ZMOD 125]) :
    u = x := by
  by_contra! ne
  let G := sectionOf h (by decide)
  let H := sectionOf p (by decide)
  have even (L : Band T 0) (fix : ∀ i k, ((T (L.idx i k)).val:ℤ) ≡
      (T (L.idx i 0)).val [ZMOD 125]) : L.EvenRows := by
    intro i k
    obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp (fix i k)
    rw [L.code,L.code] at hv
    change (L.Z i k:K) = L.Z i 0
    rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
    exact ⟨v,by norm_num at hv ⊢;omega⟩
  have eg := even G f
  have eh := even H g
  have cg : G.Changes := Band.changes ht ne h p eg
  have ch : H.Changes := Band.changes ht ne.symm p h eh
  have diff : (H.t:K) ≠ G.t := by change (rep u:K) ≠ rep x;simpa using ne
  obtain ⟨P⟩ := G.prepare ht diff rfl eg cg ch
  obtain ⟨Q⟩ := H.prepare ht diff.symm rfl eh ch cg
  have dg : 3 ≤ (bins G.A).card := P.large Q ht diff rfl ch
  have dh : 3 ≤ (bins H.A).card := Q.large P ht diff.symm rfl cg
  have dis : Disjoint (bins G.A) (bins H.A) := by
    apply Finset.disjoint_left.mpr
    intro r hr hr'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    obtain ⟨j,_,e⟩ := mem_image.mp hr'
    exact P.apart Q ht diff rfl i j e
  have bound := card_le_card (subset_univ (bins G.A ∪ bins H.A))
  rw [card_union_of_disjoint dis,card_univ,ZMod.card] at bound
  omega

#print axioms separate125
end Torus.Five.Profile
