import TorusFiveArborOrbitRayCover

/- Adapted from TorusFiveArborAheadOutside, TorusFiveArborAheadAdvance for arbitrary maximal conics. -/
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

variable (h:Multi (q^a) n p d f) (w:CoverDense (q^a) p l f S U) (same:Fixed f U z)
include h w same

theorem CoverDense.too_few {i:I} (ext:projection p f i∉S) :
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

theorem CoverDense.outside {i j:I} (u:projection p f i∉S) (b:projection p f j∉S) :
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

namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [Fact q.Prime] (ha:0<a) (h:Multi (q^a) n p d f)
    {x:ZMod (q^a)} (full:scene p f x⊆S) {i:I} (ext:projection p f i∉S)
include ha h full ext

theorem CoverDense.advance (w:CoverDense (q^a) p l f S U) (same:Fixed f U (q^b:ℕ))
    (wide:l+2*(q^a*(2*l+4)) < p+1) :
    ∃ V:Finset I, CoverDense (q^a) p (nextLoss (q^a) l) f S V ∧ Fixed f V (q^(b+1):ℕ):=by
  let z:ℤ:=↑(q^b:ℕ)
  let Y:=apart U f S q z i
  have size:Y.card≤q^a*(2*l+4):=w.too_few (q:=q) (a:=a) (z:=z) (i:=i) ha h same ext
  have agree (j:I) (hj:j∈U \ Y):step q f z j=step q f z i:=by
    obtain ⟨W,N⟩:=mem_sdiff.mp hj
    by_cases K:projection p f j∈S
    · exact Classical.byContradiction fun g=>N (mem_filter.mpr ⟨W,K,g⟩)
    exact w.outside (q:=q) (a:=a) (z:=z) (x:=x) (i:=j) (j:=i) ha h same full wide K ext
  refine ⟨U \ Y,⟨w.anchor,?_,?_⟩,?_⟩
  · intro j u
    exact mem_sdiff.mpr ⟨w.out j u,fun y=>u (mem_filter.mp y).2.1⟩
  · have :=card_sdiff_add_card_inter U Y
    have :=card_le_card (inter_subset_right (s₁:=U) (s₂:=Y))
    have :=w.many
    unfold nextLoss
    omega
  intro j hj l hl
  exact next_fixed (f:=f) (b:=b) (q:=q) (i:=j) (j:=l) (same j (mem_sdiff.mp hj).1 l (mem_sdiff.mp hl).1)
    ((agree j hj).trans (agree l hl).symm)

end Torus.Near
