import TorusFiveFallThree
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ}

def Prefix (p a d:ℕ) (z:ℕ→ℤ) :=
  ∀ x<p^a, ∀ y<p^a, (p:ℤ)^d ∣ z y-z x

theorem Prefix.flat (b : Prefix p (a+1) (d+1) z) : ¬Active (root p z) := by
  rintro ⟨i,j,ne⟩
  apply ne
  rw [root,root,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
  have pos := Nat.pow_pos (prime p).pos (n:=a)
  apply (dvd_pow_self _ (Nat.succ_ne_zero d)).trans
  exact b _ (by simpa only [put_zero] using put_lt i pos) _ (by simpa only [put_zero] using put_lt j pos)

theorem Prefix.step (lip : Lip p z) (b : Prefix p (a+1) d z) {r:F}
    (absent : ∀ x<p^(a+1), load (a+1) d r z x=0) (i:F) :
    Prefix p a d (child z i) := by
  have pos := Nat.pow_pos (prime p).pos (n:=a)
  have zero {l:F} {x:ℕ} (hx : x<p^a) : cross a d r z l x=0 :=
    Nat.eq_zero_of_add_eq_zero_right (by rw [←load_step lip,absent _ (put_lt l hx)])
  let w (x:ℕ) := (z x-z 0)/(p:ℤ)^d
  have rep (x:ℕ) (hx:x<p^(a+1)) : (p:ℤ)^d*w x=z x-z 0 :=
    Int.mul_ediv_cancel' (b _ (Nat.pow_pos (prime p).pos) _ hx)
  let g (l:F) (x:ℕ) := (w (put l x):F)-r*l
  have sep {s l:F} {x y:ℕ} (hx : x<p^a) (hy : y<p^a) (eq : g l y=g s x) : l=s := by
    by_contra ne
    apply no_match ne hy (zero hx)
    have rel : z (put l y)-z (put s x)=(p:ℤ)^d*(w (put l y)-w (put s x)) := by
      rw [mul_sub,rep _ (put_lt l hy),rep _ (put_lt s hx)]; ring
    rw [matchAt,rel,mul_assoc,show 0+1+d=d+1 by omega,pow_succ]
    apply Int.ModEq.mul_left'
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
    unfold g at eq
    linear_combination eq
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

#print axioms Prefix.step
end Torus.Pencil
