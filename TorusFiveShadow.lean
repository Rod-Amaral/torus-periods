import TorusFiveView

/-! Projecting a valid table preserves the number of points in each column
    when at least two columns are occupied. -/
namespace Torus.Five
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

def View.regular (V : View T) := (0 < V.w ∧ ¬ 5 ∣ V.S) ∨ V.d=3

theorem View.allowed (V : View T) (reg : V.regular) (s : K) :
    ¬ 5 ∣ V.dir s ∨ V.d = 3 := by
  rcases reg with ⟨hw,hS⟩|last
  · left
    intro h
    exact hS ((Nat.dvd_add_left (dvd_mul_of_dvd_left
      (dvd_pow_self 5 hw.ne') s.val)).mp h)
  exact Or.inr last

def View.col (V : View T) (a : K) := V.pts.filter fun i => (V.X i:K) = a

def View.shadow (V : View T) : Plane := fun a => (V.col a).image fun i => (V.Y i:K)

theorem View.present (V : View T) (a b : K) (h : b ∈ V.shadow a) :
    ∃ i ∈ V.pts, (V.X i:K) = a ∧ (V.Y i:K) = b := by
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  exact ⟨i,hi,hx,he⟩

theorem View.arc (V : View T) (ht : Valid T) (reg : V.regular) : Arc V.shadow := by
  intro x y z yx zx r hr b hb c hc eq
  obtain ⟨i,hi,rfl,rfl⟩ := V.present _ _ hr
  obtain ⟨j,hj,rfl,rfl⟩ := V.present _ _ hb
  obtain ⟨k,hk,rfl,rfl⟩ := V.present _ _ hc
  have ij : i ≠ j := by rintro rfl;exact yx rfl
  have ik : i ≠ k := by rintro rfl;exact zx rfl
  have m := V.separate ht (((V.Y j:K)-V.Y i)/((V.X j:K)-V.X i)) (V.allowed reg _) hi hj hk ij ik
    (div_mul_cancel₀ _ (sub_ne_zero.mpr yx)).symm (by
      rw [eq,div_mul_cancel₀ _ (sub_ne_zero.mpr zx)])
  rw [m]

theorem View.count (V : View T) (ht : Valid T) (reg : V.regular)
    (a : K) {x : I} (hx : x ∈ V.pts) (ne : (V.X x:K) ≠ a) :
    (V.shadow a).card = (V.col a).card := by
  apply card_image_iff.mpr
  intro i hi j hj e
  obtain ⟨hi,ei⟩ := mem_filter.mp hi
  obtain ⟨hj,ej⟩ := mem_filter.mp hj
  change (V.X i:K) = a at ei
  change (V.X j:K) = a at ej
  change (V.Y i:K) = (V.Y j:K) at e
  have xi : x ≠ i := by rintro rfl; exact ne ei
  have xj : x ≠ j := by rintro rfl; exact ne ej
  apply V.separate ht (((V.Y j:K)-V.Y x)/(a-V.X x)) (V.allowed reg _) hx hi hj xi xj
  · rw [e,ei,div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)]
  rw [ej,div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)]

#print axioms View.arc
#print axioms View.count
end Torus.Five
