import TorusFiveBinaryLock

/-! The two height digits can be assigned as labels on each oval. -/
namespace Torus.BinaryCases.Board
open Finset
variable {p : ℕ} (D : Board p 2)

def band (r : Bit) := D.oval D.row r

theorem band_arc (r : Bit) : Arc (D.band r) := (size D.rows r).2.1
theorem band_size (r : Bit) : (D.band r).card = p+1 := (size D.rows r).2.2.1

theorem pick_exists (r : Bit) (x : XY p) :
    ∃ i, x ∈ D.band r → D.row i = r ∧ D.tag i = x := by
  by_cases h : x ∈ D.band r
  · obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact ⟨i,fun _ => ⟨mem_slots.mp hi,e⟩⟩
  exact ⟨0,fun hs => absurd hs h⟩

noncomputable def pick (r : Bit) (x : XY p) := Classical.choose (D.pick_exists r x)
noncomputable def code (r : Bit) (x : XY p) :=
  (D.digit 1 (D.pick r x), D.digit 2 (D.pick r x))

variable {D} {r s : Bit} {x y z : XY p}

theorem picked (hx : x ∈ D.band r) : D.row (D.pick r x) = r ∧ D.tag (D.pick r x) = x :=
  Classical.choose_spec (D.pick_exists r x) hx

theorem exclusive (rs : r ≠ s) (hx : x ∈ D.band r) (nx : x ∉ D.band s) :
    D.Only (D.pick r x) := by
  intro t ht
  rw [(picked hx).1] at ht
  have eq := (show ∀ a b c : Bit, a ≠ b → a ≠ c → c = b by decide) _ _ _ rs ht
  rw [(picked hx).2,eq]
  exact nx

theorem low_eq (rs : r ≠ s) (hx : x ∈ D.band r) (hy : y ∈ D.band r)
    (nx : x ∉ D.band s) (ny : y ∉ D.band s) :
    (D.code r x).1 = (D.code r y).1 :=
  next_digit D.first (exclusive rs hx nx) (exclusive rs hy ny)

theorem chord (rs : r ≠ s) (hx : x ∈ D.band r) (hy : y ∈ D.band r)
    (hz : z ∈ D.band s) (ne : x ≠ y) (line : det x y z = 0) : D.code r x ≠ D.code r y := by
  intro eq
  let i := D.pick r x
  let j := D.pick r y
  let l := D.pick s z
  have ri : D.row i = r := (picked hx).1
  have rj : D.row j = r := (picked hy).1
  have rl : D.row l = s := (picked hz).1
  have xi : D.tag i = x := (picked hx).2
  have xj : D.tag j = y := (picked hy).2
  have xl : D.tag l = z := (picked hz).2
  have ij : i ≠ j := fun e => ne (xi.symm.trans ((congrArg D.tag e).trans xj))
  have il : i ≠ l := fun e => rs (ri.symm.trans ((congrArg D.row e).trans rl))
  have jl : j ≠ l := fun e => rs (rj.symm.trans ((congrArg D.row e).trans rl))
  apply D.cap _ _ _ ij il jl
  apply (split (split_aux Nat.prime_two D.hp D.ho 2) _ _ _).mpr
  constructor
  · have fst : (D.f j).1 ≡ (D.f i).1 [ZMOD (↑(2:ℕ):ℤ)] :=
      (ZMod.intCast_eq_intCast_iff ..).mp (rj.trans ri.symm)
    have h₀ : D.digit 1 j = D.digit 1 i := congrArg Prod.fst eq.symm
    have h₁ : D.digit 2 j = D.digit 2 i := congrArg Prod.snd eq.symm
    simp only [digit,Int.ediv_one] at h₀ h₁
    have snd := Repeat.join (q:=2) (w:=2)
      ((ZMod.intCast_eq_intCast_iff ..).mp h₀) ((ZMod.intCast_eq_intCast_iff ..).mp h₁)
    refine ⟨0,1,(D.f l).1-(D.f i).1,(D.f l).2-(D.f i).2,?_,?_,by rw [one_mul],by rw [one_mul]⟩
    · rw [zero_mul,Int.modEq_iff_dvd]
      simpa using Int.modEq_iff_dvd.mp fst
    · rw [zero_mul,Int.modEq_iff_dvd]
      simpa [show 2^2 = (2:ℕ)*2 by decide] using Int.modEq_iff_dvd.mp snd
  rw [plane_det D.hp]
  change det (D.tag i) (D.tag j) (D.tag l) = 0
  rwa [xi,xj,xl]

theorem shared_unique (rs : r ≠ s) (hx : x ∈ D.band r) (hy : y ∈ D.band r)
    (hz : x ∈ D.band s) (eq : D.code r x = D.code r y) : x = y := by
  by_contra ne
  exact chord rs hx hy hz ne (by simp [det]) eq

#print axioms chord
#print axioms low_eq
end Torus.BinaryCases.Board
