import TorusShortCubes
import TorusFiveWeaveLimit
namespace Torus.Pencil.Pad
open Torus.Digits Torus.Tree
variable {p a b k x y z : ℕ} [Fact p.Prime]

structure Head (p:ℕ) where
  code : Fin (p^2) → ℤ
  pairs : ∀ a b:Fin (p^2), a≠b →
    Cube.factor p a b ∣ code b-code a ∧ ¬(p:ℤ)^3*Cube.factor p a b ∣ code b-code a
  distinct : ∀ {a b c:Fin (p^2)}, a≠b → a≠c → b≠c →
    ¬Digits.Flat ((p:ℤ)^2) ((p:ℤ)^4) (a.val,code a) (b.val,code b) (c.val,code c)

theorem head (odd:2<p) (ne:p≠5) : Nonempty (Head p) := by
  by_cases t:p=3
  · subst p
    exact ⟨⟨fun i => Torus.Short.code Torus.Short.ternary i,Torus.Short.ternary.pairs,
      fun a b c => Torus.Short.distinct Torus.Short.ternary a b c⟩⟩
  have odd' := (prime p).eq_two_or_odd
  obtain ⟨C⟩ := Cube.design (p:=p) (by omega)
  exact ⟨⟨fun i => Cube.code C i,Cube.pairs C,fun a b c => Cube.distinct C a b c⟩⟩

variable (C : Head p) (w : ℕ→ℤ)

def digit (p : ℕ) [Fact p.Prime] (x : ℕ) : Fin (p^2) := ⟨x%(p^2),Nat.mod_lt _ (Nat.pow_pos (Tree.prime p).pos)⟩
def pack (x:ℕ) := C.code (digit p x)+(p:ℤ)^5*w (x/(p^2))
def pt (x : ℕ) : Point := (x,pack C w x)



theorem first_x (x : ℕ) : (pt C w x).1 ≡ (digit p x).val [ZMOD (p:ℤ)^2] := by
  rw [← Int.natCast_pow]
  exact (Int.natCast_modEq_iff.mpr (show x ≡ x%(p^2) [MOD (p^2)] from (Nat.mod_mod _ _).symm))

theorem first_y (x : ℕ) : pack C w x ≡ C.code (digit p x) [ZMOD (p:ℤ)^4] := by
  unfold pack
  exact low_dvd (pow_dvd_pow (p:ℤ) (by decide : 4 ≤ 5))

theorem pull (h : x%(p^2) = y%(p^2)) :
    pack C w x - pack C w y = (p:ℤ)^5*(w (x/(p^2))-w (y/(p^2))) := by
  simp only [pack,digit,h,mul_sub,add_sub_add_left_eq_sub]

theorem shared1 (h : (p:ℤ) ∣ (x:ℤ)-y) :
    (p:ℤ) ∣ pack C w x-pack C w y := by
  have e : (digit p y).val%p = (digit p x).val%p := by
    have e' : y ≡ x [MOD p] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h)
    simp only [digit,Nat.mod_mod_of_dvd _ (show p ∣ (p^2) from dvd_pow_self _ (by decide))]
    exact e'
  apply (((first_y C w x).sub (first_y C w y)).of_dvd (dvd_pow_self (p:ℤ) (by decide : 4 ≠ 0))).dvd_iff.mpr
  by_cases eq : digit p y = digit p x
  · rw [eq]; simp
  have dy := (C.pairs _ _ eq).1
  rwa [Cube.factor,ite_eq_left e] at dy


#print axioms head
end Torus.Pencil.Pad
