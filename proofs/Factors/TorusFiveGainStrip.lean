import TorusFiveGainChoose
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {r i j k l:ZMod p} {c:ℤ}

def Scaled (p a d:ℕ) (z w:ℕ→ℤ) :=
  ∀ x<p^a, ∀ y<p^a, z y-z x=(p:ℤ)^d*(w y-w x)

theorem CanCut.strip (h:Feasible p (a+1) (n+d) z) (g:CanCut p a d z) :
    ∃ w, Feasible p (a+1) n w ∧ Scaled p (a+1) d z w := by
  induction d generalizing z with
  | zero => exact ⟨z,h,fun _ _ _ _ => by simp⟩
  | succ d ih =>
    obtain ⟨r,nr,small⟩ := g 0 (Nat.succ_pos d)
    have q := spare h.lip (limited h.free) nr small
    have more : CanCut p a d (Torus.Tree.cut p (a+1) z) := by
      intro t ht
      obtain ⟨u,nu,v⟩ := g (t+1) (by omega)
      exact ⟨u,nu,fun x hx => by rw [←shift_load h.lip q _ _ hx];exact v x hx⟩
    obtain ⟨w,hw,s⟩ := ih (h.cut q) more
    refine ⟨w,hw,?_⟩
    intro x hx y hy
    rw [cut_diff h.lip q hx hy,s x hx y hy,pow_succ',mul_assoc]

def branch2 (z:ℕ→ℤ) (i j:F) (x:ℕ) := z (put i (put j x))

theorem DistinctRows.descend (ha:0<a) (D : DistinctRows p (a+1) (child z i))
    (h : Feasible p (a+3) (n+5) z) (odd:2<p) :
    ∃ (j:F) (w:ℕ→ℤ), Feasible p (a+1) n w ∧ Scaled p (a+1) 5 (branch2 z i j) w := by
  obtain ⟨j,g⟩ := D.gain ha h odd
  obtain ⟨w,e,s⟩ := g.strip ((h.restrict i).restrict j)
  refine ⟨j,w,e,?_⟩
  intro x hx y hy
  unfold branch2
  rw [dy h.lip,dy (Lip.sub h.lip i),s x hx y hy]
  ring

#print axioms CanCut.strip
#print axioms DistinctRows.descend
end Torus.Pencil
