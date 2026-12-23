import TorusFiveFallSeparate
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d j:ℕ} {i l:ZMod p} {c:ℤ}

theorem Separated.cost (ha : 1<a) (s : Separated a d z i l c)
    (h : Feasible p (a+1) n z) (li : l≠i) (nc : (c:F)≠0) :
    heightIndex p a + d + 1 ≤ n := by
  by_contra! no
  obtain ⟨r,ar⟩ := s.absent h li nc
  have up := index_high p ha
  have b := h.raise_height (b:=(heightIndex p a-1)+d+1) (by omega)
  obtain ⟨x,hx,gt⟩ := direction (by omega : 0<a) (by omega : a≤heightIndex p a-1)
    (by omega) (b.restrict i) (s.initial h.lip) r
  exact gt.ne' (ar x hx)

def branch (p : ℕ) [Fact p.Prime] : ℕ → (ℕ→ℤ) → ℕ → ℕ→ℤ
  | 0, z, _ => z
  | j+1, z, b => branch p j (child z (b:ZMod p)) (b/p)

theorem Feasible.branch (h : Feasible p (a+j) (n+j) z) (b:ℕ) :
    Feasible p a n (Torus.Pencil.branch p j z b) := by
  induction j generalizing z b with
  | zero => exact h
  | succ j ih => exact ih (h.restrict (b:ZMod p)) (b/p)

theorem branch_cost (ha : 1<a) (h : Feasible p (a+1+j) n z)
    {b:ℕ} (s : Separated a d (branch p j z b) i l c)
    (li : l≠i) (nc : (c:F)≠0) :
    heightIndex p a + j + d + 1 ≤ n := by
  by_contra! no
  have up := index_high p ha
  have b' := h.raise_height (b:=(heightIndex p a+d)+j) (by omega)
  have := s.cost ha (b'.branch b) li nc
  omega

#print axioms Separated.cost
#print axioms branch_cost
end Torus.Pencil
