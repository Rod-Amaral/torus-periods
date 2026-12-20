import TorusCubeBlock

/-! Translate between the field digits and integer coordinates. -/
namespace Torus.Cube
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

open Digits

theorem nz (p : ℕ) [Fact p.Prime] : (p:ℤ) ≠ 0 := by exact_mod_cast (Tree.prime p).ne_zero

theorem word_eq (a : Fin (p^2)) : word (a.val : F) (↑(a.val/p)) = (a.val:ℤ) := by
  have ha : a.val/p < p := (Nat.div_lt_iff_lt_mul (Tree.prime p).pos).mpr (by
    rw [← sq]; exact a.isLt)
  unfold word
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ha]
  exact_mod_cast Nat.mod_add_div a.val p

theorem words {a b : Fin (p^2)} (ab : a ≠ b) :
    ((a.val:F),(↑(a.val/p):F)) ≠ ((b.val:F),(↑(b.val/p):F)) := by
  intro e
  obtain ⟨e,f⟩ := Prod.mk.inj e
  have h := word_eq a
  rw [e,f,word_eq b] at h
  exact ab (Fin.ext (by exact_mod_cast h.symm))

def factor (p x y : ℕ) : ℤ := if x % p = y % p then p else 1

variable (C : Design p)

def code (a : ℕ) : ℤ := C.out a (↑(a/p))

theorem pairs (a b : Fin (p^2)) (ab : a ≠ b) :
    factor p a b ∣ code C b-code C a ∧ ¬(p:ℤ)^3*factor p a b ∣ code C b-code C a := by
  have eq : a.val%p=b.val%p ↔ (a.val:F)=(b.val:F) := by
    rw [← (ZMod.val_injective p).eq_iff,ZMod.val_natCast,ZMod.val_natCast]
  unfold factor code
  split
  next h =>
    have e := eq.mp h
    have ne : (↑(a.val/p):F) ≠ (↑(b.val/p):F) := fun h => words ab (Prod.ext e h)
    rw [e,← pow_succ]
    exact C.same_pair _ ne
  next h =>
    rw [mul_one]
    exact ⟨one_dvd _,C.other_pair (mt eq.mpr h) _ _⟩

theorem distinct {a b c : Fin (p^2)} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ¬Flat ((p:ℤ)^2) ((p:ℤ)^4) (a.val,code C a) (b.val,code C b) (c.val,code C c) := by
  have h := C.block (words ab) (words ac) (words bc)
  unfold Design.point at h
  rw [word_eq a,word_eq b,word_eq c] at h
  exact h

theorem low_block {a b : ℕ} (ha : 2 ≤ a) (hb : 4 ≤ b) {A B C' : Point}
    {i j k : Fin (p^2)} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ax : A.1 ≡ i.val [ZMOD (p:ℤ)^2]) (ay : A.2 ≡ code C i [ZMOD (p:ℤ)^4])
    (bx : B.1 ≡ j.val [ZMOD (p:ℤ)^2]) (by' : B.2 ≡ code C j [ZMOD (p:ℤ)^4])
    (cx : C'.1 ≡ k.val [ZMOD (p:ℤ)^2]) (cy : C'.2 ≡ code C k [ZMOD (p:ℤ)^4]) :
    ¬Flat ((p:ℤ)^a) ((p:ℤ)^b) A B C' := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  have h1 := pow_dvd_pow (p:ℤ) ha
  have h2 := pow_dvd_pow (p:ℤ) hb
  exact distinct C ij ik jk ⟨X,Y,Z,W,(hx.of_dvd h1).trans (bx.sub ax),
    (hy.of_dvd h2).trans (by'.sub ay),(hz.of_dvd h1).trans (cx.sub ax),
    (hw.of_dvd h2).trans (cy.sub ay),e⟩

end Torus.Cube
