import TorusFiveArborTangentCredit
namespace Torus.Chain.Canopy.Tangent
open Finset Torus.Tree
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}
variable {A : Finset (ZMod p × ZMod p)}
noncomputable section
variable {B : ZMod p → Finset (ZMod p)}

def grid (B : F → Finset F) : Finset (F × F) := univ.biUnion (fun i => {i} ×ˢ B i)
def allow (B : F → Finset F) (i : F) :=
  (B i ×ˢ slopes p).filter (fun t => ∀ j, j ≠ i → t.1+t.2*(j-i) ∉ B j)

theorem mem_grid {v : F × F} : v ∈ grid B ↔ v.2 ∈ B v.1 := by
  rcases v with ⟨i,x⟩
  simp [grid]

theorem own : columns (grid B) i = (B i).card := by
  have K : (grid B).filter (fun z => z.1=i) = {i} ×ˢ B i := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_grid,mem_product,mem_singleton]
    constructor
    · rintro ⟨V,rfl⟩;exact ⟨rfl,V⟩
    rintro ⟨rfl,V⟩;exact ⟨V,rfl⟩
  simp [columns,weight,K]

theorem colors : palette (grid B) = univ.biUnion B := by
  ext x
  simp only [palette,mem_image,mem_grid,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨⟨a,b⟩,V,rfl⟩
    exact ⟨a,V⟩
  rintro ⟨a,V⟩
  exact ⟨(a,x),V,rfl⟩

theorem mem_allow {r : F} :
    (x,r) ∈ allow B i ↔ x ∈ B i ∧ r ≠ 0 ∧ ∀ j, j ≠ i → x+r*(j-i) ∉ B j := by
  simp [allow,slopes,and_assoc]

theorem only {r : F} (W : (x,r) ∈ allow B i) :
    (grid B).filter (fun v => bias r v = x-r*i) = {(i,x)} := by
  obtain ⟨K,_,E⟩ := mem_allow.mp W
  ext ⟨j,y⟩
  rw [mem_filter,mem_grid,mem_singleton,Prod.mk.injEq]
  change y ∈ B j ∧ y - r*j = x - r*i ↔ j=i ∧ y=x
  constructor
  · rintro ⟨Y,L⟩
    by_cases J : j=i
    · subst j; exact ⟨rfl,sub_left_inj.mp L⟩
    exact (E j J (by rwa [show x+r*(j-i)=y by linear_combination -L])).elim
  rintro ⟨rfl,rfl⟩
  exact ⟨K,rfl⟩

theorem allocation (B : F → Finset F) :
    (∑ i, (allow B i).card) ≤ (singles (grid B)).card := by
  rw [←card_sigma]
  let g := fun t : Σ _ : F, F × F => (t.2.2, t.2.1-t.2.2*t.1)
  apply card_le_card_of_injOn g
  · rintro ⟨i,x,r⟩ V
    have L := (mem_sigma.mp V).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr
      ⟨(mem_allow.mp L).2.1,mem_univ _⟩,mem_univ _⟩,by simp [g,size,weight,only L]⟩
  rintro ⟨i,x,r⟩ V ⟨j,y,s⟩ W Q
  obtain ⟨R,H⟩ := Prod.mk.inj Q
  change r=s at R
  subst s
  change x-r*i = y-r*j at H
  have D := only (mem_sigma.mp V).2
  rw [H,only (mem_sigma.mp W).2,singleton_inj] at D
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj D
  rfl

theorem affordable (M : ∀ i, 2 ≤ (B i).card) (D : ∃ i, (B i).card < (univ.biUnion B).card) :
    ∃ i, (B i).card < (univ.biUnion B).card ∧
        ((allow B i).card:ℚ) + credit p (univ.biUnion B).card < credit p (B i).card := by
  have X (i : F) : 1 < columns (grid B) i := by rw [own];exact_mod_cast M i
  have Y (i : F) : (B i).card ≤ (univ.biUnion B).card :=
    card_le_card (subset_biUnion_of_mem B (mem_univ i))
  have J := select _ (allocation B) X (by simpa only [own,colors,Nat.cast_le] using Y)
    (by simpa only [own,colors,Nat.cast_lt] using D)
  simpa only [own,colors,Nat.cast_lt] using J

#print axioms affordable
end
end Torus.Chain.Canopy.Tangent
