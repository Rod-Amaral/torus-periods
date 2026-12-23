import TorusFiveArborGapCore
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S:Finset (XY p)} {V:Finset I}

variable (h:Grid q p k d f) (w:AnchorCore q p d f S V) {m:ℤ}
  (same:∀ i∈V, ∀ j∈V, (f i).2 ≡ (f j).2 [ZMOD m])
include h w same

theorem AnchorCore.hit {i:I} (ext:projection p f i∉S) (c:Q) :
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
  have b := w.anchor.overlap ((Tree.prime q).two_le.trans_lt h.lt)
    arc (by rw [e];exact g) (by rw [e];exact t) no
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

theorem AnchorCore.too_few {i:I} (ext:projection p f i∉S) :
    (apart V f S q m i).card≤q*(2*(q*loss d)+4) := by
  let H (c:Q) := (over V f m i c).filter fun j => projection p f j∈S
  have sub : apart V f S q m i ⊆ univ.biUnion H := by
    intro j hj
    obtain ⟨a,b,c⟩ := mem_filter.mp hj
    obtain ⟨u,hu⟩ := reach a c
    exact mem_biUnion.mpr ⟨u,mem_univ _,mem_filter.mpr ⟨hu,b⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have cmp := sum_le_sum (s:=univ) (fun c _ => w.hit h same ext c)
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at cmp
  exact cmp

variable {x:ZMod q} (full:scene p f x⊆S) (wide:Wide q p d)
include full wide

theorem AnchorCore.outside {i j:I} (a:projection p f i∉S) (b:projection p f j∉S) :
    step q f m i=step q f m j := by
  by_contra ne
  have sub : part V (base q f) x ⊆ apart V f S q m i ∪ apart V f S q m j := by
    intro l hl
    obtain ⟨v,e⟩ := mem_part.mp hl
    have mem : projection p f l ∈ S := by
      apply full
      exact mem_image.mpr ⟨l,mem_part.mpr ⟨mem_univ _,e⟩,rfl⟩
    by_cases g : step q f m l=step q f m i
    · exact mem_union_right _ (mem_filter.mpr ⟨v,mem,fun d => ne (g.symm.trans d)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨v,mem,g⟩)
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (w.too_few h same a) (w.too_few h same b)))
  have := w.big x
  unfold Wide at wide
  omega

#print axioms AnchorCore.outside
end Torus.Near
