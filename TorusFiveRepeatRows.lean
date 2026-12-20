import TorusFiveTwice

/-! Digit propagation on two repeated ovals, at arbitrary binary depth. -/
namespace Torus.BinaryCases.Repeated
open Finset Tall Average Geo
variable {p : ℕ} {ι : Type} [Fintype ι]

structure Rows (p : ℕ) (ι : Type) [Fintype ι] where
  S : Bit → Finset (XY p)
  G : ι → XY p
  R : ι → Bit
  V : Finset ι
  d : ι → Bit
  image : ∀ r, S r = (part univ R r).image G
  mem : ∀ i, i ∈ V ↔ ∃ s, G i ∉ S s
  large : ∀ r, 3 ≤ (part V R r).card
  tilted : ∀ c e, let T := part V (turn R d c) e
                  T.card ≤ p+1 ∧ (3 ≤ T.card → Arc (T.image G) ∧ (T.image G).card = T.card)

namespace Rows
variable (D : Rows p ι) {r s : Bit} {i j : ι}

theorem contains (i) : D.G i ∈ D.S (D.R i) := by
  rw [D.image]
  exact mem_image.mpr ⟨i,mem_part.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem private_point (hi : i ∈ D.V) (rs : D.R i ≠ s) : D.G i ∉ D.S s := by
  obtain ⟨u,hu⟩ := (D.mem i).mp hi
  have ne : D.R i ≠ u := fun h => hu (h ▸ D.contains i)
  rwa [(show ∀ x y z : Bit, x ≠ y → x ≠ z → y = z by decide) _ _ _ rs ne]

open Classical in
noncomputable def shade (r : Bit) (x : XY p) :=
  decide (∃ i ∈ D.V, D.R i = r ∧ D.G i = x ∧ D.d i = 1)

theorem shade_tag (hi : i ∈ D.V) (e : D.R i = r) :
    D.shade r (D.G i) = Board.bit (D.d i) := by
  classical
  have ht := D.tilted 0 r
  rw [show turn D.R D.d 0 = D.R by ext x; simp [turn]] at ht
  have inj := card_image_iff.mp (ht.2 (D.large r)).2
  simp only [shade,Board.bit,decide_eq_decide]
  constructor
  · rintro ⟨j,hj,ej,tj,dj⟩
    have eq := inj (mem_part.mpr ⟨hj,ej⟩) (mem_part.mpr ⟨hi,e⟩) tj
    rwa [← eq]
  exact fun h => ⟨i,hi,e,rfl,h⟩

theorem middle (rs : r ≠ s) :
    Between (D.S r) (D.S s) (D.shade r) (D.shade s) := by
  classical
  intro x hx nx y hy ny ne z hz nz eq bits
  rw [D.image] at hx hy hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
  have a := (mem_part.mp hi).2
  have b := (mem_part.mp hj).2
  have c := (mem_part.mp hl).2
  have vi := (D.mem i).mpr ⟨s,nx⟩
  have vj := (D.mem j).mpr ⟨s,ny⟩
  have vl := (D.mem l).mpr ⟨r,nz⟩
  rw [D.shade_tag vi a,D.shade_tag vj b] at bits
  rw [D.shade_tag vl c,D.shade_tag vi a]
  apply congrArg Board.bit
  by_contra miss
  let w := turn D.R D.d 1
  let U := part D.V w (w i)
  have ij : w j = w i := by simp [w,turn,a,b,Board.bit_inj _ _ bits]
  have il : w l = w i :=
    (show ∀ x y u v : Bit, x ≠ y → u ≠ v → x-1*u = y-1*v by decide) _ _ _ _
      (by rw [c,a];exact rs.symm) miss
  have ui : i ∈ U := mem_part.mpr ⟨vi,rfl⟩
  have uj : j ∈ U := mem_part.mpr ⟨vj,ij⟩
  have ul : l ∈ U := mem_part.mpr ⟨vl,il⟩
  have rem : D.G l ∈ D.S s := c ▸ D.contains l
  have n1 : D.G i ≠ D.G l := fun e => nx (e.symm ▸ rem)
  have n2 : D.G j ≠ D.G l := fun e => ny (e.symm ▸ rem)
  have big : 2 < U.card := two_lt_card.mpr ⟨i,ui,j,uj,l,ul,mt (congrArg D.G) ne,
    mt (congrArg D.G) n1,mt (congrArg D.G) n2⟩
  exact ((D.tilted 1 (w i)).2 big).1 _ (mem_image_of_mem _ ui) _ (mem_image_of_mem _ uj)
    _ (mem_image_of_mem _ ul) ne n1 n2 eq

#print axioms middle
end Rows
end Torus.BinaryCases.Repeated
