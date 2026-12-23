import TorusFiveNearGrid
namespace Torus.Near
open Finset Tall Average TangentProof
open scoped Classical
variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S:Finset (XY p)} {V:Finset I}

def loss (d:ℕ) := d+2*(3*d+5)

structure Core (q p d:ℕ) {I:Type} [Fintype I] (f:I→Point) (S:Finset (XY p)) (V:Finset I) : Prop where
  arc : Arc S
  card : S.card=p+1
  big : ∀ c:ZMod q, p+1≤(part V (base q f) c).card+loss d
  out : ∀ i:I, projection p f i∉S → i∈V
  link : ∀ i∈V, projection p f i∈S →
    ∃ j l:I, j≠l ∧ base q f j=base q f l ∧ projection p f j∉S ∧ projection p f l∉S ∧
      det (projection p f j) (projection p f l) (projection p f i)=0

theorem Grid.small_overlap (h:Grid q p k d f) (a:Arc S) (e:S.card=p+1)
    {c:Q} (ext:¬scene p f c⊆S) :
    (S∩scene p f c).card≤2*d+4 := by
  obtain ⟨b,t,v⟩ := h.rows c
  have := h.enough
  have w := (h.column c).1
  have H := overlap (Tree.prime p) ((Tree.prime q).two_le.trans_lt h.lt)
    _ _ a b e (by omega) (by omega) ext
  omega

theorem Grid.enough_after (h:Grid q p k d f) (E:Finset (XY p)) (c:Q)
    (bound:E.card≤2*(3*d+5)) :
    p+1≤(part (univ.filter fun i => projection p f i∉E) (base q f) c).card+loss d := by
  let T := part (univ.filter fun i => projection p f i∉E) (base q f) c
  have sub : scene p f c ⊆ T.image (projection p f) ∪ E := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    by_cases v:projection p f i∈E
    · exact mem_union_right _ v
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_part.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,v⟩,(mem_part.mp hi).2⟩,rfl⟩)
  have := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le bound))
  obtain ⟨_,u,v⟩ := h.rows c
  change p+1≤T.card+loss d
  unfold loss
  omega

#print axioms Grid.small_overlap
end Torus.Near
