import TorusFiveNearHit
namespace Torus.Near
open Finset Tall Average TangentProof
open scoped Classical
variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S:Finset (XY p)} {V:Finset I}

def apart (V:Finset I) (f:I→Point) (S:Finset (XY p)) (q:ℕ) (m:ℤ) (i:I) :=
  V.filter fun j => projection p f j∈S ∧ step q f m j≠step q f m i

def Wide (q p d:ℕ) := 2*(q*(2*(q*loss d)+4))+loss d < p+1

omit [Fintype I] in
theorem reach {m:ℤ} {i j:I} (hi:i∈V) (ne:step q f m i≠step q f m j) :
    ∃ c:Q, i∈over V f m j c := by
  let c := (base q f i - base q f j)/(step q f m i-step q f m j)
  have hc : c*(step q f m i-step q f m j)=base q f i-base q f j :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  refine ⟨c,mem_part.mpr ⟨hi,?_⟩⟩
  change base q f i-c*step q f m i=base q f j-c*step q f m j
  linear_combination -hc

variable (h:Grid q p k d f) (w:Core q p d f S V) {m:ℤ}
  (same:∀ i∈V, ∀ j∈V, (f i).2 ≡ (f j).2 [ZMOD m])
include h w same

theorem Core.too_few {i:I} (ext:projection p f i∉S) :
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

variable {x:ZMod q} (full:scene p f x=S) (wide:Wide q p d)
include full wide

theorem Core.outside {i j:I} (a:projection p f i∉S) (b:projection p f j∉S) :
    step q f m i=step q f m j := by
  by_contra ne
  have sub : part V (base q f) x ⊆ apart V f S q m i ∪ apart V f S q m j := by
    intro l hl
    obtain ⟨v,e⟩ := mem_part.mp hl
    have mem : projection p f l ∈ S := by
      rw [←full]
      exact mem_image.mpr ⟨l,mem_part.mpr ⟨mem_univ _,e⟩,rfl⟩
    by_cases g : step q f m l=step q f m i
    · exact mem_union_right _ (mem_filter.mpr ⟨v,mem,fun d => ne (g.symm.trans d)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨v,mem,g⟩)
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (w.too_few h same a) (w.too_few h same b)))
  have := w.big x
  unfold Wide at wide
  omega

#print axioms Core.outside
end Torus.Near
