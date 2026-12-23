import TorusFiveWaveExamples
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

omit [Fact p.Prime] in
theorem tilt_free {d:ℕ} (h:Free p a (p^n) z) (le:n≤a+(d+1)) :
    Free p a (p^n) (fun x => z x + (p:ℤ)^d*x) := by
  intro i hi j hj k hk ij ik jk
  rintro ⟨r,s,t,u,rx,ry,sx,sy⟩
  have undo (x:ℕ) (b:ℤ) (hx : (x:ℤ)-i ≡ b*t [ZMOD (p^a:ℕ)])
      (hy : (p:ℤ)*(z x+p^d*x)-p*(z i+p^d*i) ≡ b*u [ZMOD (p^n:ℕ)]) :
      (p:ℤ)*z x-p*z i ≡ b*(u-p^(d+1)*t) [ZMOD (p^n:ℕ)] := by
    have e : (p:ℤ)^(d+1)*(x-i) ≡ (p:ℤ)^(d+1)*(b*t) [ZMOD (p^n:ℕ)] := by
      rw [Nat.cast_pow] at hx ⊢
      apply Int.ModEq.of_dvd (pow_dvd_pow _ le)
      rw [add_comm,pow_add]
      exact hx.mul_left'
    convert hy.sub e using 1 <;> ring
  exact h i hi j hj k hk ij ik jk ⟨r,s,t,u-(p:ℤ)^(d+1)*t,rx,undo _ _ rx ry,sx,undo _ _ sx sy⟩

theorem top_limit {d:ℕ} (h:Free p (a+1) (p^n) z) (le:n≤a+1+(d+1))
    {x:ℕ} (hx:x<p^(a+1)) (r:ZMod p) :
    load (a+1) d r z x≤p^a := by
  by_cases ne : r≠0
  · exact load_any h hx ne
  push Not at ne
  subst r
  apply le_trans _ (load_any (d:=d) (tilt_free h le) hx (one_ne_zero : (1:ZMod p)≠0))
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro j _
  split
  next b =>
    rw [ite_eq_left]
    refine ⟨b.1,?_⟩
    have g := b.2
    simp only [matchAt,ZMod.val_zero,Int.natCast_zero,mul_zero,zero_mul] at g
    simp only [matchAt,ZMod.val_one,Int.natCast_one,mul_one]
    convert g.add (Int.ModEq.refl ((p:ℤ)^d*((y:ℤ)-x))) using 1 <;> ring
  exact Nat.zero_le _

#print axioms top_limit
end Torus.Pencil
