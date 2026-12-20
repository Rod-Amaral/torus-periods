import TorusFiveFinal

/-! A layer contains points with the same first d digits of the table.
    Its possible lines admit projections with zero or one fixed input digit. -/
namespace Torus.Five
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

structure Layer (T : Data) where
  pts : Finset I
  d : ℕ
  le : d ≤ 3
  a : ℤ
  Z : I → ℤ
  value : ∀ x ∈ pts, ((T x).val:ℤ) = a + 5^d*Z x

def Layer.view (L : Layer T) {j w : ℕ} (width : j+w=2) {s : ℕ} (range : s < 5^w)
    (u b : ℤ) : View T where
  pts := L.pts.filter fun i => (5:ℤ)^j ∣ (i.val:ℤ)-u ∧ (25:ℤ) ∣ L.Z i-s*(i.val:ℤ)-b
  X i := ((i.val:ℤ)-u) / 5^j
  Y i := (L.Z i-s*(i.val:ℤ)-b) / 25
  j := j
  w := w
  S := s
  d := L.d
  width := width
  range := range
  level := L.le
  step := by
    intro x hx i hi
    have xi := (mem_filter.mp hx).2.1
    have ii := (mem_filter.mp hi).2.1
    rw [mul_sub,Int.mul_ediv_cancel' ii,Int.mul_ediv_cancel' xi]
    ring
  lift := by
    intro x hx i hi
    obtain ⟨hx,_,ex⟩ := mem_filter.mp hx
    obtain ⟨hi,_,ei⟩ := mem_filter.mp hi
    rw [L.value _ hi,L.value _ hx,pow_add]
    linear_combination -(5:ℤ)^L.d * Int.mul_ediv_cancel' ei + (5:ℤ)^L.d * Int.mul_ediv_cancel' ex

theorem Layer.select (L : Layer T) {j w : ℕ} (width : j+w=2) {s : ℕ} (range : s < 5^w)
    (u b : ℤ) {x : I} (hx : x ∈ L.pts) {q : ℤ}
    (loc : (x.val:ℤ)-u = 5^j*q) (line : (25:ℤ) ∣ L.Z x-s*(x.val:ℤ)-b)
    {r : K} (e : (q:K) = r) : x ∈ (L.view width range u b).col r := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hx,⟨q,loc⟩,line⟩,?_⟩
  change ((((x.val:ℤ)-u)/5^j:ℤ):K) = r
  rw [loc,Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by decide : (5:ℤ) ≠ 0)),e]

theorem View.injective (V : View T) (ht : Valid T) (reg : V.regular)
    {a b : K} (ab : a ≠ b) (other : (V.col b).Nonempty) :
    Set.InjOn (fun i => (V.Y i:K)) (V.col a) := by
  obtain ⟨x,hx⟩ := other
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  have eq := V.count ht reg a hx (fun e => ab (e.symm.trans h))
  exact card_image_iff.mp eq

theorem View.cap (V : View T) (ht : Valid T) (reg : V.regular)
    {a b : K} (ab : a ≠ b) (other : (V.col b).Nonempty) : (V.col a).card ≤ 5 := by
  obtain ⟨x,hx⟩ := other
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  rw [← V.count ht reg a hx (fun e => ab (e.symm.trans h))]
  exact (V.arc ht reg).rules.bound a

#print axioms Layer.select
end Torus.Five
