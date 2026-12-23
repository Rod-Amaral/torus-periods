import TorusFiveShrinkLines
namespace Torus.Pencil.Ternary
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
open Torus.Pencil.Trio.Deeper
variable {u v w:ℕ→ℤ} {m:ℕ}


def localRule (a:ℕ) (w:ℕ→ℤ) :=
  ∀x<(3:ℕ)^(a+4),∀y<(3:ℕ)^(a+4),∀d:ℕ,1≤d→d≤3→
   (3:ℤ)^(a+d)∣(y:ℤ)-x → (3:ℤ)^d∣w y-w x

theorem rule_of_lip (h:Lip 3 z) {c:ℤ} (e:∀x<3^(a+4),z x=c+(3:ℤ)^a*w x) :
    localRule a w:=by
  intro x hx y hy d _ _ g
  have E:=h (i:=a+d) (x:=x) (y:=y) g
  rw [Nat.cast_ofNat] at E
  rw [e _ hy,e _ hx,add_sub_add_left_eq_sub,←mul_sub,pow_add] at E
  exact (mul_dvd_mul_iff_left (by positivity:(3:ℤ)^a≠0)).mp E

def stretch (a:ℕ) (w:ℕ→ℤ) (i:ℕ) := (3:ℤ)^a*w (i%3^(a+4))

theorem localRule.lip (h:localRule a w) : Lip 3 (stretch a w):=by
  intro j x y e
  unfold stretch
  rw [←mul_sub]
  by_cases le:a+4≤j
  · have eq:x%3^(a+4)=y%3^(a+4):=Digits.mod_nat.mp ((pow_dvd_pow _ le).trans e)
    simp [eq]
  by_cases low:j≤a
  · exact (pow_dvd_pow (3:ℤ) low).trans (dvd_mul_right _ _)
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (le_of_not_ge low)
  have g:(3:ℤ)^(a+d)∣(↑(y%3^(a+4)):ℤ)-↑(x%3^(a+4)):=by
    rw [show (3:ℤ)=↑(3:ℕ) from rfl,Digits.mod_nat]
    unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (show a+d≤a+4 by omega)),
       Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (show a+d≤a+4 by omega))]
    exact Digits.mod_nat.mp e
  have pos:=Nat.pow_pos (prime 3).pos (n:=a+4)
  rw [pow_add]
  exact mul_dvd_mul_left _ (h _ (Nat.mod_lt x pos) _ (Nat.mod_lt y pos) d (by omega) (by omega) g)

theorem localRule.expand (h:localRule a w) (cap:columns (3^(a+4)) (3^(a+8)) w) :
    Feasible 3 (a+4) (2*(a+4)+1) (stretch a w):=by
  refine ⟨h.lip,?_⟩
  rw [show 2*(a+4)+1=a+1+(a+8) by omega]
  exact (compression (q:=a) (c:=0) (n:=a+8) (w:=w) (fun x hx=>by
    rw [zero_add,stretch,Nat.mod_eq_of_lt hx])).mpr cap

#print axioms localRule.expand

end Torus.Pencil.Ternary
