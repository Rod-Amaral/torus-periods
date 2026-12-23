import TorusFiveGlobalSize
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

variable {i v f:Tag q a p}

def carryBits (p h:ℕ) (u Y:ℤ) : ℕ → ℤ
  | 0 => Y
  | n+1 => piece h (span h) u + (p:ℤ)*carryBits p (h+span h) u Y n

theorem extent_le (n h:ℕ) : h≤extent h n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => exact (Nat.le_add_right h _).trans (ih _)

theorem Agree.lower {g:ℕ} (H:Agree h X Y Z) (le:g≤h) : Agree g X Y Z :=
  ⟨(pow_dvd_pow _ le).trans H.1,(pow_dvd_pow _ le).trans H.2⟩

abbrev Dummy (p:ℕ) := Interleave.Group 0 p
def ghost (x:Fin p) : Dummy p := (0,⟨0,by decide⟩,x)

theorem flat_dummy {x y z:Dummy p} : OnGrid t x y z := by
  refine ⟨0,0,0,0,?_,?_,?_,?_,by ring⟩ <;> simp [Int.ModEq]

theorem bits {x y z:Dummy p}
    (odd:Nat.Coprime 2 p) (big:p≤2^t) (e:x.1=y.1) (f:x.1=z.1)
    (g:Agree h (Cell 0 t x) (Cell 0 t y) (Cell 0 t z))
    (ok:(x≠y ∧ x≠z ∧ y≠z) ∨ Agree (extent h n) (Cell 0 t x) (Cell 0 t y) (Cell 0 t z))
    (L:channel p (m+n) (col x) (col y) (col z) (carryBits p h (Cell 0 t x) X n)
      (carryBits p h (Cell 0 t y) Y n) (carryBits p h (Cell 0 t z) Z n)) :
    Agree (extent h n) (Cell 0 t x) (Cell 0 t y) (Cell 0 t z) ∧ channel p m (col x) (col y) (col z) X Y Z := by
  induction n generalizing h with
  | zero => exact ⟨g,L⟩
  | succ n ih =>
    rw [carryBits,carryBits,carryBits] at L
    have next : Agree (h+span h) (Cell 0 t x) (Cell 0 t y) (Cell 0 t z) := by
      rcases ok with ⟨a,b,c⟩|u
      · exact agree_piece big a b c e f flat_dummy g (integer_test odd big g (take_digit L))
      exact Agree.lower u (extent_le n _)
    exact ih next ok (strip_digit ((Nat.zero_le _).trans_lt x.2.2.isLt) L
      (piece_same next.1).symm (piece_same next.2).symm)

#print axioms bits
end Torus.PairCode
