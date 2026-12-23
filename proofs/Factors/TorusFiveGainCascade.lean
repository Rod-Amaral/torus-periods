import TorusFiveGainStrip
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {r i j k l:ZMod p} {c:ℤ}

structure Fork (p a:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (i:ZMod p) : Prop where
  fixed : ∀ j:ZMod p, ∀ x<p^a,
    branch2 z i j x ≡ branch2 z i j 0 [ZMOD (p:ℤ)^4]
  diff : ∀ j l:ZMod p, l≠j →
    ¬branch2 z i l 0 ≡ branch2 z i j 0 [ZMOD (p:ℤ)^4]

theorem Fork.rows (A:Fork p a z i) (lip:Lip p z) :
    DistinctRows p a (child z i) := by
  constructor
  · intro j x hx
    have e := A.fixed j x hx
    unfold branch2 at e
    rw [Int.modEq_iff_dvd,dy lip,pow_succ'] at e
    rw [Int.modEq_iff_dvd]
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp e
  intro j l lj e
  apply A.diff j l lj
  unfold branch2
  rw [Int.modEq_iff_dvd,dy lip,pow_succ']
  exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp e)

inductive Cascade (p a:ℕ) [Fact p.Prime] : ℕ → (ℕ→ℤ) → Prop
  | stop {z:ℕ→ℤ} : Cascade p a 0 z
  | step {k:ℕ} {z:ℕ→ℤ} {i:ZMod p}
      (fork:Fork p (a+2*k) z i)
      (next:∀ (j:ZMod p) (w:ℕ→ℤ), Scaled p (a+2*k) 5 (branch2 z i j) w →
        Cascade p a k w) :
      Cascade p a (k+1) z

variable {b:ℕ}

theorem Cascade.bound (odd:2<p) (ha:1<a) (A:Cascade p a b z)
    (h:Feasible p (a+2*b) n z) : heightIndex p a+5*b≤n := by
  induction A generalizing n with
  | stop => simpa using h.index_le (by omega)
  | @step k z i fork next ih =>
    obtain ⟨u,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show a+2*k≠0 by omega)
    rw [Nat.succ_eq_add_one] at eq
    rw [eq] at fork
    rw [show a+2*(k+1)=u+3 by omega] at h
    have D := fork.rows h.lip
    have := D.cost (by omega) h odd
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show 5≤n by omega)
    rw [e,add_comm 5] at h
    obtain ⟨j,w,small,S⟩ := D.descend (by omega) h odd
    rw [←eq] at small S
    have := ih j w S small
    omega

#print axioms Cascade.bound
end Torus.Pencil
