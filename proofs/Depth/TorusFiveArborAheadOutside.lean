import TorusFiveArborAheadDense
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [Fact q.Prime] {z:ℤ} (ha:0<a)
include ha

omit [Fact p.Prime] [Fintype I] in
theorem unit_reach {i j:I} (hi:i∈U) (ne:step q f z i≠step q f z j) :
    ∃ c:Q, i∈beam U f z j c := by
  have E:¬ (f i).2/z ≡ (f j).2/z [ZMOD q]:=
    fun L => ne ((ZMod.intCast_eq_intCast_iff _ _ _).mpr L)
  obtain ⟨c,C⟩:=Tall.shift (Tree.prime q) ha E (base (q^a) f i) (base (q^a) f j)
  exact ⟨c,mem_part.mpr ⟨hi,C⟩⟩

variable (h:Multi (q^a) n p d f) (w:Dense (q^a) p l f S U) (same:Fixed f U z)
include h w same

theorem Dense.too_few {i:I} (ext:projection p f i∉S) :
    (apart U f S q z i).card≤q^a*(2*l+4) := by
  let H (c:Q) := (beam U f z i c).filter fun j => projection p f j∈S
  have sub : apart U f S q z i ⊆ univ.biUnion H := by
    intro j hj
    obtain ⟨a,b,c⟩ := mem_filter.mp hj
    obtain ⟨u,hu⟩ := unit_reach ha a c
    exact mem_biUnion.mpr ⟨u,mem_univ _,mem_filter.mpr ⟨hu,b⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have cmp := sum_le_sum (s:=univ) (fun c _ => w.hit h same ext c)
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at cmp
  exact cmp

variable {x:ZMod (q^a)} (full:scene p f x⊆S) (wide:l+2*(q^a*(2*l+4)) < p+1)
include full wide

theorem Dense.outside {i j:I} (u:projection p f i∉S) (b:projection p f j∉S) :
    step q f z i=step q f z j := by
  by_contra ne
  have sub : part U (base (q^a) f) x ⊆ apart U f S q z i ∪ apart U f S q z j := by
    intro l hl
    obtain ⟨v,e⟩ := mem_part.mp hl
    have mem : projection p f l ∈ S := by
      apply full
      exact mem_image.mpr ⟨l,mem_part.mpr ⟨mem_univ _,e⟩,rfl⟩
    by_cases g : step q f z l=step q f z i
    · exact mem_union_right _ (mem_filter.mpr ⟨v,mem,fun d => ne (g.symm.trans d)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨v,mem,g⟩)
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (w.too_few ha h same u) (w.too_few ha h same b)))
  have := lost_multi (p:=p) U (base (q^a) f) w.many (fun c=>by
    apply le_trans _ (h.column c).1
    apply card_le_card
    exact fun i hi=>mem_part.mpr ⟨mem_univ _,(mem_part.mp hi).2⟩) x
  omega

end Torus.Near
