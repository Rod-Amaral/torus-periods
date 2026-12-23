import TorusFivePeakHalf
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ}

theorem Prefix.thin_step (lip : Lip p z) (b : Prefix p (a+1) d z) {r:F}
    (small : ∀ i:F, ∀ x<p^a, 2*cross a d r z i x<p^a) (i:F) :
    (∀ x<p^a, cross a d r z i x=0) ∧ Prefix p a d (child z i) := by
  have pos := Nat.pow_pos (prime p).pos (n:=a)
  let w (x:ℕ) := (z x-z 0)/(p:ℤ)^d
  have rep (x:ℕ) (hx:x<p^(a+1)) : (p:ℤ)^d*w x=z x-z 0 :=
    Int.mul_ediv_cancel' (b _ (Nat.pow_pos (prime p).pos) _ hx)
  let g (l:F) (x:ℕ) := (w (put l x):F)-r*l
  have test {s l:F} {x y:ℕ} (hx : x<p^a) (hy : y<p^a) :
      matchAt p d 0 r ((put l y:ℤ)-put s x) (z (put l y)-z (put s x)) ↔ g l y=g s x := by
    have rel : z (put l y)-z (put s x)=(p:ℤ)^d*(w (put l y)-w (put s x)) := by
      rw [mul_sub,rep _ (put_lt l hy),rep _ (put_lt s hx)]; ring
    rw [matchAt,rel,mul_assoc,show 0+1+d=d+1 by omega,pow_succ]
    have ne := pow_ne_zero d (Int.natCast_ne_zero.mpr (prime p).ne_zero)
    rw [show ∀ v w:ℤ, (p:ℤ)^d*v ≡ (p:ℤ)^d*w [ZMOD (p:ℤ)^d*p] ↔ v ≡ w [ZMOD (p:ℤ)] from
      fun _ _ => ⟨Int.ModEq.mul_left_cancel' ne,fun h => h.mul_left'⟩,
      ←ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val,g]
    constructor <;> intro e <;> linear_combination e
  have low (s:F) (x:ℕ) (hx:x<p^a) :
      2*(∑ l:F, ∑ y∈range (p^a), if l≠s ∧ g l y=g s x then 1 else 0 : ℕ)<p^a := by
    apply lt_of_eq_of_lt _ (small s x hx)
    unfold cross
    congr 1
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro y hy
    simp only [test (s:=s) (l:=l) hx (mem_range.mp hy)]
  have sep {s l:F} {x y:ℕ} (hx : x<p^a) (hy : y<p^a) (eq : g l y=g s x) : l=s :=
    under_half _ g low s l _ hx _ hy eq
  constructor
  · intro x hx
    apply sum_eq_zero
    intro l _
    apply sum_eq_zero
    intro y hy
    have d := mem_range.mp hy
    exact ite_eq_right (fun k => k.1 (sep hx d ((test hx d).mp k.2)))
  have inj : Function.Injective (fun l => g l 0) := fun _ _ e => sep pos pos e
  have fixed (x:ℕ) (hx:x<p^a) : (w (put i x):F)=w (put i 0) := by
    obtain ⟨l,e⟩ := (Finite.injective_iff_surjective.mp inj) (g i x)
    have li : l=i := sep hx pos e
    subst l
    exact sub_left_inj.mp e.symm
  intro x hx y hy
  have eq := (ZMod.intCast_eq_intCast_iff _ _ p).mp ((fixed x hx).trans (fixed y hy).symm)
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp eq
  refine ⟨c,?_⟩
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (prime p).ne_zero)
  rw [←dy lip]
  linear_combination rep _ (put_lt i hx) - rep _ (put_lt i hy) +
    (p:ℤ)^d*hc

#print axioms Prefix.thin_step
end Torus.Pencil
