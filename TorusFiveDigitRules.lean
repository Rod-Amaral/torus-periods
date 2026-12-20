import TorusFiveDigitWalk

/-! A pair of parametrized conics, with the shared parameters removed. -/
namespace Torus.BinaryCases.Rigid
open Geo
variable {p : ℕ}

def returnH (a b d : ZMod p) : Chord p :=
  fun x y t => t^2 - (a-d*x*y)*t - b - d*(x+y)

def reverseH (a b d : ZMod p) : Root p := fun u => 1-u*(a+b*u+d*u^2)

def build (U V : Root p) (L M : Chord p) : Rules p where
  live s x := if s then decide (V x ≠ 0) else decide (U x ≠ 0)
  link s x y z := if s then
    decide (x ≠ y ∧ V x ≠ 0 ∧ V y ≠ 0 ∧ U z ≠ 0 ∧ M x y z = 0)
    else decide (x ≠ y ∧ U x ≠ 0 ∧ U y ≠ 0 ∧ V z ≠ 0 ∧ L x y z = 0)

def sameT (a b : ZMod p) :=
  build (rp a b 0) (rp a b 0) (front a b 0) (back a b 0)

def diffT (a d : ZMod p) :=
  let b := 1-a-d
  build (rh a b d) (reverseH a b d) (side a b d) (returnH a b d)

variable [NeZero p]

def verify (hyperbola : Bool) (a b : ZMod p) (key : ℕ) :=
  if hyperbola then decide (b=0) || check (diffT a b) key
  else decide (a=0 ∨ a=1 ∧ b=0) || check (sameT a b) key

def table (p : ℕ) [NeZero p] (h : Bool) (keys : List (List ℕ)) :=
  (List.range p).all fun a => (List.range p).all fun b =>
    verify h (a : ZMod p) (b : ZMod p) ((keys[a]?.getD [])[b]?.getD 0)

def Complete (p : ℕ) [NeZero p] (h : Bool) := ∀ a b : ZMod p, ∃ n, verify h a b n

theorem validate {h : Bool} {keys : List (List ℕ)} (pr : table p h keys) : Complete p h := by
  intro a b
  have ha := List.all_eq_true.mp pr a.val (List.mem_range.mpr a.val_lt)
  have hb := List.all_eq_true.mp ha b.val (List.mem_range.mpr b.val_lt)
  simp only [ZMod.natCast_zmod_val] at hb
  exact ⟨_,hb⟩

theorem same_fixed (pr : Complete p false) {a b : ZMod p} (nz : a ≠ 0)
    (diff : ¬ (a=1 ∧ b=0)) : Fixed (sameT a b) := by
  obtain ⟨n,h⟩ := pr a b
  apply check_sound (w:=n)
  simpa [verify,nz,diff] using h

theorem diff_fixed (pr : Complete p true) {a d : ZMod p} (nz : d ≠ 0) :
    Fixed (diffT a d) := by
  obtain ⟨n,h⟩ := pr a d
  apply check_sound (w:=n)
  simpa [verify,nz] using h

#print axioms validate
#print axioms same_fixed
#print axioms diff_fixed
end Torus.BinaryCases.Rigid
