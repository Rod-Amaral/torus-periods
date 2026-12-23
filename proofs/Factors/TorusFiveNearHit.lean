import TorusFiveNearFind
namespace Torus.Near
open Finset Tall Average TangentProof
open scoped Classical
variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S:Finset (XY p)} {V:Finset I}

def slab (V:Finset I) (f:I→Point) (m:ℤ) (c e:Q) :=
  part V (fun i => (base q f i) - c*((((f i).2/m:ℤ)):Q)) e

def step (q:ℕ) (f:I→Point) (m:ℤ) (i:I) : ZMod q := ((f i).2/m:ℤ)

def over (V:Finset I) (f:I→Point) (m:ℤ) (i:I) (c:Q) :=
  slab V f m c (base q f i-c*step q f m i)

variable (h:Grid q p k d f) (w:Core q p d f S V) {m:ℤ}
  (same:∀ i∈V, ∀ j∈V, (f i).2 ≡ (f j).2 [ZMOD m])
include h w same

theorem Core.hit {i:I} (ext:projection p f i∉S) (c:Q) :
    ((over V f m i c).filter fun j => projection p f j∈S).card≤2*(q*loss d)+4 := by
  let Z := over V f m i c
  have small (e:Q) := h.section (slab V f m c e) (tilt f V m same c e)
  have size := lost (p:=p) V (fun j => base q f j-c*step q f m j)
    w.many (fun e => (small e).1) (base q f i-c*step q f m i)
  change p+1≤Z.card+q*loss d at size
  have g : Z.card ≤ p+1 := (small _).1
  change (Z.filter fun j => projection p f j∈S).card≤_
  by_cases t:3≤Z.card
  case neg =>
    exact (card_filter_le _ _).trans (by omega)
  obtain ⟨arc,e⟩ := (small (base q f i-c*step q f m i)).2 t
  change (Z.image (projection p f)).card=Z.card at e
  change Arc (Z.image (projection p f)) at arc
  have no:¬Z.image (projection p f) ⊆ S :=
    fun sub => ext (sub (mem_image.mpr ⟨i,mem_part.mpr ⟨w.out _ ext,rfl⟩,rfl⟩))
  have b := overlap (Tree.prime p) ((Tree.prime q).two_le.trans_lt h.lt)
    _ _ w.arc arc w.card (by rw [e];exact g) (by rw [e];exact t) no
  rw [e] at b
  let H := Z.filter fun j => projection p f j∈S
  have sub : H.image (projection p f) ⊆ S∩Z.image (projection p f) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp hj).2,mem_image.mpr ⟨_,(mem_filter.mp hj).1,rfl⟩⟩
  have l := (card_le_card sub).trans b
  rw [card_image_of_injOn ((card_image_iff.mp e).mono (show (H:Set I)⊆Z from filter_subset _ _))] at l
  change H.card≤_
  omega

#print axioms Core.hit
end Torus.Near
