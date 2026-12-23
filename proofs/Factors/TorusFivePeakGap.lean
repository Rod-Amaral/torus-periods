import TorusFivePeakThin
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {r:ZMod p}

theorem Prefix.gap (lip:Lip p z) (b:Prefix p (a+1) d z)
    (small:∀ x<p^(a+1), 2*load (a+1) d r z x<p^a) :
    ∀ x<p^(a+1), load (a+1) d r z x=0 := by
  induction a generalizing z with
  | zero =>
    intro x hx
    have := small x hx
    rw [pow_zero] at this
    omega
  | succ a ih =>
    have step := b.thin_step lip (r:=r) (by
      intro i x hx
      have g := small _ (put_lt i hx)
      rw [load_step lip] at g
      omega)
    have all (i:F) (x:ℕ) (hx:x<p^(a+1)) :
        2*load (a+1) d r (child z i) x<p^a := by
      have g := small _ (put_lt i hx)
      rw [load_step lip,(step i).1 _ hx,zero_add,mul_left_comm,pow_succ'] at g
      exact Nat.lt_of_mul_lt_mul_left g
    intro x hx
    let i:F := x
    have k : x/p < p^(a+1) := (Nat.div_lt_iff_lt_mul (prime p).pos).mpr (by rwa [←pow_succ])
    have e : put i (x/p)=x := by simp [i,put,ZMod.val_natCast,Nat.mod_add_div]
    rw [←e]
    rw [load_step lip,(step i).1 _ k,ih (lip.sub i) (step i).2 (all i) _ k]
    simp

theorem Prefix.dichotomy (lip:Lip p z) (b:Prefix p (a+1) d z) (r:F) :
    (∀ x<p^(a+1), load (a+1) d r z x=0) ∨ ∃ x<p^(a+1), p^a≤2*load (a+1) d r z x := by
  by_cases e : ∀ x<p^(a+1), 2*load (a+1) d r z x<p^a
  · exact Or.inl (b.gap lip e)
  push Not at e
  exact Or.inr e

theorem Feasible.half (ha:0<a) (h:Feasible p (a+1) n z)
    (b:Prefix p (a+1) d z) (tight:n≤heightIndex p (a+1)+d)
    (nr:r≠0) : ∃ x<p^(a+1), p^a≤2*load (a+1) d r z x := by
  apply (b.dichotomy h.lip r).resolve_left
  intro absent
  obtain ⟨w,hw,aw⟩ := (h.raise_height tight).cut_absent b absent
  obtain ⟨x,hx,eq⟩ := minimum_fill ha hw nr
  exact (Nat.pow_pos (prime p).pos).ne' (eq.symm.trans (aw x hx))

#print axioms Prefix.dichotomy
#print axioms Feasible.half
end Torus.Pencil
