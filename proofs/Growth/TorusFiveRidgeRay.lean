import TorusFiveRidgeLoss
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

variable {i j k:ℤ}
open Fair (baseEq firstDiff ray digitEq dig)
variable [Fact q.Prime]

theorem chase (eq:j ≡ i [ZMOD (q^b:ℕ)]) (ne:¬k ≡ i [ZMOD (q^b:ℕ)]) :
    Line q n (loc u i) (loc u j) (loc w k) := by
  obtain ⟨r,h,e,d⟩ := firstDiff ne
  exact ray (c:=(w-u)/(dig q (q^r) k-dig q (q^r) i)) (baseEq h.le eq) e
    (by rw [digitEq (Fact.out:q.Prime).pos h eq]; ring) (by field_simp [sub_ne_zero.mpr d])
end Torus.Duplex.Ridge
