import TorusFiveBinaryLeast

/-! Full row partitions and turns of a common prefix. -/
namespace Torus.BinaryCases
open Finset
abbrev Bit := ZMod 2
abbrev Slot (p : ℕ) := Fin (2*(p+1))

structure Board (p k : ℕ) where
  hp : p.Prime
  large : 11 ≤ p
  f : Slot p → Point
  cap : Cap (2*p) (2^k*p) f

namespace Board
variable {p k : ℕ} (D : Board p k)

include D in
theorem ho : 2 < p := by have := D.large; omega

def row (i : Slot p) : Bit := (D.f i).1
def tag (i : Slot p) := xy p (D.f i)
def digit (m : ℤ) (i : Slot p) : Bit := ↑((D.f i).2/m)
def turned (m : ℤ) (c : Bit) (i : Slot p) := D.row i - c * D.digit m i
def slots (w : Slot p → Bit) (r : Bit) := univ.filter (fun i => w i = r)
def oval (w : Slot p → Bit) (r : Bit) := (slots w r).image D.tag

def Prefix (m : ℤ) := ∀ i j, (D.f i).2 ≡ (D.f j).2 [ZMOD m]
def Partition (w : Slot p → Bit) :=
  ∀ r, ∀ i ∈ slots w r, ∀ j ∈ slots w r, ∀ l ∈ slots w r,
    Line 2 (2^k) (D.f i) (D.f j) (D.f l)

variable {D} {w : Slot p → Bit} {r : Bit} {m : ℤ}

theorem mem_slots {i : Slot p} : i ∈ slots w r ↔ w i = r := by simp [slots]
theorem tag_in (D : Board p k) (w : Slot p → Bit) (i : Slot p) :
    D.tag i ∈ D.oval w (w i) := mem_image.mpr ⟨i,mem_slots.mpr rfl,rfl⟩

theorem turn_partition (h : D.Prefix m) (c : Bit) : D.Partition (D.turned m c) := by
  intro r i hi j hj l hl
  have move (t) (ht : t ∈ slots (D.turned m c) r) :
      ∃ a : ℤ, (D.f t).1 - (D.f i).1 ≡ a*c.val [ZMOD 2] ∧
        (D.f t).2 - (D.f i).2 = a*m := by
    have hh := (mem_slots.mp ht).trans (mem_slots.mp hi).symm
    have et := Int.emod_add_mul_ediv (D.f t).2 m
    rw [show (D.f t).2 % m = (D.f i).2 % m from h t i] at et
    refine ⟨(D.f t).2/m - (D.f i).2/m,?_,?_⟩
    · change _ ≡ _ [ZMOD (↑(2:ℕ):ℤ)]
      rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,
        ZMod.natCast_zmod_val,Int.cast_sub,Int.cast_sub]
      unfold turned digit row at hh
      linear_combination hh
    · linear_combination (Int.emod_add_mul_ediv (D.f i).2 m) - et
  obtain ⟨a,ax,ay⟩ := move j hj
  obtain ⟨b,bx,by'⟩ := move l hl
  exact ⟨a,b,c.val,m,ax,by rw [ay],bx,by rw [by']⟩

theorem first (D : Board p k) : D.Prefix 1 := fun i j => by simp [Int.ModEq]

theorem rows (D : Board p k) : D.Partition D.row := by
  rw [show D.row = D.turned 1 0 from funext fun i => by simp [turned]]
  exact turn_partition D.first 0

theorem size (part : D.Partition w) (r : Bit) :
    (slots w r).card = p+1 ∧ Arc (D.oval w r) ∧ (D.oval w r).card = p+1 ∧
    Set.InjOn D.tag (slots w r : Set (Slot p)) := by
  have bound (u : Bit) := slice_arc (q:=2) Nat.prime_two D.hp D.ho
    (plane p D.hp D.ho).le D.f D.cap (slots w u) (part u)
  have total : (slots w 0).card + (slots w 1).card = 2*(p+1) := by
    have e : (univ : Finset Bit) = {0,1} := by decide
    have t := Average.total univ w
    rw [e,sum_insert (by decide),sum_singleton,card_univ,Fintype.card_fin] at t
    exact t
  have card : (slots w r).card = p+1 := by
    have := (bound 0).1
    have := (bound 1).1
    rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) r with rfl|rfl <;> omega
  obtain ⟨arc,eq⟩ := (bound r).2 (by have := D.ho; omega)
  exact ⟨card,arc,eq.trans card,card_image_iff.mp eq⟩

#print axioms turn_partition
#print axioms size
end Board
end Torus.BinaryCases
