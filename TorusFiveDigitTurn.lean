import TorusFiveDigitPrivate

/-! Any new binary digit on the private points respects the two incidence rules. -/
namespace Torus.BinaryCases.Board
open Finset Tall Average Geo
variable {p k : ℕ} (D : Board p k)

def bit (r : Bit) : Bool := decide (r = 1)

theorem bit_inj : ∀ x y, bit x = bit y → x = y := by decide

open Classical in
noncomputable def shade (m : ℤ) (r : Bit) (x : XY p) :=
  decide (∃ i, D.row i = r ∧ D.tag i = x ∧ D.digit m i = 1)

variable {D} {r s : Bit} {i j l : Slot p} {m : ℤ}

theorem shade_tag (e : D.row i = r) :
    D.shade m r (D.tag i) = bit (D.digit m i) := by
  classical
  simp only [shade,bit,decide_eq_decide]
  constructor
  · rintro ⟨j,hj,tj,dj⟩
    have eq := (size D.rows r).2.2.2 (mem_slots.mpr hj) (mem_slots.mpr e) tj
    rwa [← eq]
  exact fun h => ⟨i,e,rfl,h⟩

theorem link (base : D.Common m) (hi : i ∈ D.free) (hj : j ∈ D.free) (hl : l ∈ D.free)
    (same : D.row i = D.row j) (diff : D.row i ≠ D.row l) (ne : D.tag i ≠ D.tag j)
    (eq : det (D.tag i) (D.tag j) (D.tag l) = 0)
    (bits : D.digit m i = D.digit m j) : D.digit m l = D.digit m i := by
  by_contra miss
  let w := turn D.row (D.digit m) 1
  have same' : w j = w i := by simp [w,turn,same,bits]
  have third : w l = w i :=
    (show ∀ x y u v : Bit, x ≠ y → u ≠ v → x-1*u = y-1*v by decide) _ _ _ _ (Ne.symm diff) miss
  have line := tilt (b:=2^k) D.f D.free m base (1:Bit) (w i) i (mem_part.mpr ⟨hi,rfl⟩)
    j (mem_part.mpr ⟨hj,same'⟩) l (mem_part.mpr ⟨hl,third⟩)
  apply D.cap _ _ _ (fun h => ne (congrArg D.tag h)) (fun h => diff (congrArg D.row h))
    (fun h => diff (same.trans (congrArg D.row h)))
  exact (split (split_aux Nat.prime_two D.hp D.ho k) _ _ _).mpr
    ⟨line,(plane_det D.hp ..).mpr eq⟩

theorem middle (base : D.Common m) (rs : r ≠ s) :
    Between (D.shelf r) (D.shelf s) (D.shade m r) (D.shade m s) := by
  intro x hx nx y hy ny ne z hz nz eq bits
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
  have a := mem_slots.mp hi
  have b := mem_slots.mp hj
  have c := mem_slots.mp hl
  have diff : D.row i ≠ D.row l := by rwa [a,c]
  rw [shade_tag a,shade_tag b] at bits
  rw [shade_tag c,shade_tag a]
  exact congrArg bit (link base (only_if a rs nx) (only_if b rs ny) (only_if c rs.symm nz)
    (a.trans b.symm) diff ne eq (bit_inj _ _ bits))

theorem forced_pair [NeZero p] (pr : Rigid.Complete p false) (hr : Rigid.Complete p true)
    (base : D.Common m) (shared : 2 ≤ (D.shelf 0 ∩ D.shelf 1).card)
    (hi : i ∈ D.free) (hj : j ∈ D.free) (diff : D.row i ≠ D.row j) :
    D.digit m i = D.digit m j := by
  let _ : Fact p.Prime := ⟨D.hp⟩
  have many : 2 ≤ (D.shelf (D.row i) ∩ D.shelf (D.row j)).card := by
    rcases (show ∀ x y : Bit, x ≠ y → x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 by decide)
      _ _ diff with ⟨a,b⟩|⟨a,b⟩
    · rwa [a,b]
    rwa [a,b,inter_comm]
  have ne : D.shelf (D.row i) ≠ D.shelf (D.row j) := by
    intro e
    exact mem_free.mp hi _ diff (show D.tag i ∈ D.shelf (D.row j) by rw [← e];exact D.contains i)
  have both := two_common pr hr D.ho (D.arc _) (D.card _) (D.arc _) (D.card _) ne many
  have e := both _ _ (middle base diff) (middle base diff.symm)
    _ (D.contains i) (mem_free.mp hi _ diff) _ (D.contains j) (mem_free.mp hj _ diff.symm)
  rw [shade_tag rfl,shade_tag rfl] at e
  exact bit_inj _ _ e

#print axioms forced_pair
end Torus.BinaryCases.Board
