import TorusFiveArborOrbitRayTomography

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p} {s:Option (ZMod p)}

variable {m:ℤ} {V:Finset I}

def strip (p:ℕ) (V:Finset I) (f:I→Point) (x:Q):=
  (part V (base q f) x).image (projection p f)

omit [Fact q.Prime] in
theorem tile_subset (p:ℕ) (V:Finset I) (f:I→Point) (m:ℤ) (x r:Q):
    tile p V f m x r⊆strip p V f x:=by
  apply image_mono
  intro i hi
  obtain ⟨hv,hx,_⟩:=mem_filter.mp hi
  exact mem_part.mpr ⟨hv,hx⟩

theorem strip_erase (p:ℕ) (V:Finset I) (f:I→Point) (m:ℤ) (x y:Q):
    strip p V f x\strip p V f y⊆univ.biUnion (fun r:Q=>tile p V f m x r\tile p V f m y r):=by
  intro z hz
  obtain ⟨hz,ny⟩:=mem_sdiff.mp hz
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
  obtain ⟨hv,hx⟩:=mem_part.mp hi
  refine mem_biUnion.mpr ⟨step q f m i,mem_univ _,mem_sdiff.mpr ⟨?_,?_⟩⟩
  · exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hv,hx,rfl⟩,rfl⟩
  exact fun H=>ny (tile_subset p V f m y _ H)

/-- A large discrepancy can only occur in a digit class containing almost
    half of a column, in every column. -/
def heavy (q p d:ℕ) [Fact (Nat.Prime q)] (V:Finset I) (f:I→Point) (m:ℤ) (r:ZMod q):Prop:=
  ∀x:ZMod q,p+2≤2*(block V f m x r).card+2*d+2*q*(d+2)

variable (H:Panel q p d V f m)
include H

theorem Panel.rare (ho:2<q) (x y r:Q) (ne:x≠y) (lt:¬heavy q p d V f m r):
    (apartSet (tile p V f m x r) (tile p V f m y r)).card≤2*q*(d+2):=by
  rcases H.dichotomy ho x y r ne with R|R
  · exact R
  apply False.elim
  apply lt
  intro a
  have E:=apart_count (tile p V f m x r) (tile p V f m y r)
  have D:=H.diff x a r
  have D':=H.diff y a r
  rw [←H.tiles a r]
  omega

theorem Panel.strip_loss (ho:2<q) (x y:Q) (ne:x≠y) (lt:∀r,¬heavy q p d V f m r):
    (strip p V f x\strip p V f y).card+(strip p V f y\strip p V f x).card≤q*(2*q*(d+2)):=by
  apply le_trans (Nat.add_le_add
    ((card_le_card (strip_erase _ _ _ m x y)).trans card_biUnion_le)
    ((card_le_card (strip_erase _ _ _ m y x)).trans card_biUnion_le))
  rw [←sum_add_distrib]
  have B (r:Q):(tile p V f m x r\tile p V f m y r).card+
      (tile p V f m y r\tile p V f m x r).card≤2*q*(d+2):=by
    have D:=H.rare ho x y r ne (lt r)
    rw [apartSet,card_union_of_disjoint] at D
    · exact D
    exact disjoint_left.mpr fun _ h h'=>(mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have C:=sum_le_sum (s:=univ) (fun r _=>B r)
  rwa [sum_const,card_univ,ZMod.card,smul_eq_mul] at C

end
end Torus.OrbitRay
