import TorusFiveNoSmall

/-! A five-element graph without inclined triples has at most three heights. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → K} {T : Data} {n : ℕ}

def allowed (a b c : K) : Prop := a=b ∨ a+c ≠ 2*b
instance (a b c : K) : Decidable (allowed a b c) := by unfold allowed;infer_instance

set_option maxHeartbeats 1500000 in
theorem ten : ∀ a b c d : K,
    (allowed 0 a b ∧ allowed a b c ∧ allowed b c d ∧ allowed c d 0 ∧ allowed d 0 a) →
    (allowed 0 b d ∧ allowed a c 0 ∧ allowed b d a ∧ allowed c 0 b ∧ allowed d a c) →
    ({0,a,b,c,d} : Finset K).card ≤ 3 := by
  decide +kernel

theorem Clean.triple (h : Clean f) (i j k : K) (e : i+k=2*j) (ne : i ≠ k) :
    allowed (f i-f 0) (f j-f 0) (f k-f 0) := by
  unfold allowed
  by_cases ij : f i = f j
  · exact Or.inl (by rw [ij])
  right
  intro g
  have kj : f k ≠ f j := by
    intro m
    apply ij
    linear_combination g-m
  apply ne
  apply h j i k ij kj
  linear_combination (f i-f j)*e - (i-j)*g

theorem Clean.range (h : Clean f) : (univ.image f).card ≤ 3 := by
  rw [← card_image_of_injective _ (show Function.Injective (fun y : K => y-f 0) from
    fun _ _ e => sub_left_inj.mp e),image_image]
  have un : (univ : Finset K) = {0,1,2,3,4} := by decide +kernel
  rw [un]
  simp only [Function.comp_apply,image_insert,image_singleton,sub_self]
  have a := h.triple 0 1 2 (by decide) (by decide)
  have b := h.triple 1 2 3 (by decide) (by decide)
  have c := h.triple 2 3 4 (by decide) (by decide)
  have d := h.triple 3 4 0 (by decide) (by decide)
  have e := h.triple 4 0 1 (by decide) (by decide)
  have g := h.triple 0 2 4 (by decide) (by decide)
  have i := h.triple 1 3 0 (by decide) (by decide)
  have j := h.triple 2 4 1 (by decide) (by decide)
  have k := h.triple 3 0 2 (by decide) (by decide)
  have l := h.triple 4 1 3 (by decide) (by decide)
  simp only [sub_self] at a d e g i k
  exact ten _ _ _ _ ⟨a,b,c,d,e⟩ ⟨g,i,j,k,l⟩

theorem Band.repeated (G : Band T n) (ht : Valid T) :
    ∃ i z, 3 ≤ (fiber (G.val i) z).card := by
  obtain ⟨i,u|u⟩ := G.alternative ht
  · have := (G.clean ht i).range
    omega
  exact ⟨i,u⟩

#print axioms Clean.range
#print axioms Band.repeated
end Torus.Five.Profile
