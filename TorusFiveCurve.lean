import TorusFiveLocalLine

/-! Quadratic locations of the centers of the 2,2,1 rows. -/
namespace Torus.Five.Balanced
open Torus.Pencil
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a b t : ℤ}

structure Curve where
  center : ℤ → ℤ
  W : ℤ → ℤ → ℤ
  radius : ℤ → ℤ
  nz : ∀ i, (radius i:K) ≠ 0

namespace Curve
variable (F : Curve)
def height (h : ℤ) := h = 0 ∨ h = 2 ∨ h = -2
def rate (h : ℤ) := if h=0 then (0:ℤ) else if h=2 then 1 else 2
def step (i h : ℤ) := rate h * F.radius i

def present (T : Data) (d : ℕ) (a b t : ℤ) :=
  ∀ i, 0 ≤ i → i < 5 → ∀ h, height h → ∀ r : ℤ, r=1 ∨ r= -1 →
    Occurs T d a b t (i+5*(F.center i + r*F.step i h)) (i^2+h+5*F.W i h)

def onBase (s c i h e : ℤ) := 0 ≤ i ∧ i < 5 ∧ height h ∧ i^2+h=c+s*i+5*e
def off (s i h e : ℤ) := (F.W i h:K) + e - (s:K)*F.center i
def acc (s i h x : ℤ) := (x:K)*s*F.step i h

theorem point (pr : F.present T d a b t) {s c i h e : ℤ} (on : onBase s c i h e)
    {r : ℤ} (hr : r = 1 ∨ r = -1) :
    Occurs T d a b t (i+5*(F.center i + r*F.step i h)) (c+s*i+5*(F.W i h+e)) := by
  obtain ⟨lo,hi,ok,eq⟩ := on
  rw [show c+s*i+5*(F.W i h+e) = i^2+h+5*F.W i h by linear_combination -eq]
  exact pr i lo hi h ok r hr

theorem test (ht : Valid T) (small : d ≤ 3) (bn : (b:K) ≠ 0) (pr : F.present T d a b t)
    {s c i j k l m n p q r : ℤ} (sn : (s:K) ≠ 0)
    (ij : (i:K) ≠ j) (ik : (i:K) ≠ k) (jk : (j:K) ≠ k)
    (A : onBase s c i l p) (B : onBase s c j m q) (C : onBase s c k n r) :
    clear (((j:K)-k)*F.off s i l p + ((k:K)-i)*F.off s j m q + ((i:K)-j)*F.off s k n r)
      (F.acc s i l (j-k)) (F.acc s j m (k-i)) (F.acc s k n (i-j)) := by
  intro u v w hu hv hw eq
  apply projected ht small bn sn ij ik jk (F.point pr A hu) (F.point pr B hv) (F.point pr C hw)
  unfold off acc at eq
  push_cast at eq ⊢
  linear_combination eq

#print axioms test
end Curve
end Torus.Five.Balanced
