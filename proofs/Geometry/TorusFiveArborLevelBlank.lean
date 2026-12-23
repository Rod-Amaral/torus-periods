import TorusFiveArborLevelGuard
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem Blank.interior (H:Blank p (a+1) d z f V r) (lip:Lip p z)
    (hx:x<p^(a+1)) (e:f (put i x)=V):
    cross (a+1) d r z i x=0 ∧ load (a+1) d r (child z i) x=0:=by
  have B:=H.clear _ (put_lt i hx) e
  rw [load_step lip] at B
  exact ⟨(Nat.add_eq_zero_iff.mp B).1,(mul_eq_zero.mp (Nat.add_eq_zero_iff.mp B).2).resolve_left (prime p).ne_zero⟩

/-- Each child represented in the color gives a nonempty set of shifted
    residues. Absence of the direction makes these sets disjoint. -/
theorem Blank.down (H:Blank p (a+1) d z f V r) (lip:Lip p z)
    (all:∀i:F,Present p (a+1) (f ∘ put i) V) (i:F):
    Blank p a d (child z i) (f ∘ put i) V r:=by
  unfold Present at all
  choose v M C using all
  simp only [Function.comp_apply] at C
  let base:=put (0:F) (v 0)
  let w (x:ℕ):=(z x-z base)/(p:ℤ)^d
  have rep (x:ℕ) (hx:x<p^(a+2)) (e:f x=V):(p:ℤ)^d*w x=z x-z base:=
    Int.mul_ediv_cancel' (H.same _ (put_lt (0:F) (M 0)) x hx (C 0) e)
  let g (l:F) (x:ℕ):=(w (put l x):F)-r*l
  have sep {s l:F} {x y:ℕ} (hx:x<p^(a+1)) (hy:y<p^(a+1))
      (cx:f (put s x)=V) (cy:f (put l y)=V) (eq:g l y=g s x):l=s:=by
    by_contra ne
    have B:= (H.interior lip hx cx).1
    have U:0<cross (a+1) d r z s x:=by
      unfold cross
      apply lt_of_lt_of_le _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ l))
      apply lt_of_lt_of_le _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr hy))
      apply Nat.pos_of_ne_zero
      rw [ite_eq_left (show l≠s ∧ matchAt p d 0 r ((put l y:ℤ)-put s x)
        (z (put l y)-z (put s x)) from ⟨ne,?_⟩)]
      · decide
      have rel : z (put l y)-z (put s x)=(p:ℤ)^d*(w (put l y)-w (put s x)) := by
        rw [mul_sub,rep _ (put_lt l hy) cy,rep _ (put_lt s hx) cx]; ring
      rw [matchAt,rel,mul_assoc,show 0+1+d=d+1 by omega,pow_succ]
      have ne := pow_ne_zero d (Int.natCast_ne_zero.mpr (prime p).ne_zero)
      rw [show ∀ v w:ℤ, (p:ℤ)^d*v ≡ (p:ℤ)^d*w [ZMOD (p:ℤ)^d*p] ↔ v ≡ w [ZMOD (p:ℤ)] from
        fun _ _ => ⟨Int.ModEq.mul_left_cancel' ne,fun h => h.mul_left'⟩,
        ←ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
      unfold g at eq
      linear_combination eq
    omega
  have inj:Function.Injective (fun l=>g l (v l)):=fun l s e=>sep (M s) (M l) (C s) (C l) e
  have fixed (x:ℕ) (hx:x<p^(a+1)) (cx:f (put i x)=V):
      (w (put i x):F)=w (put i (v i)):=by
    obtain ⟨l,e⟩:=(Finite.injective_iff_surjective.mp inj) (g i x)
    have li:l=i:=sep hx (M l) cx (C l) e
    subst l
    exact sub_left_inj.mp e.symm
  refine ⟨?_,fun x hx cx=>(H.interior lip hx (i:=i) cx).2⟩
  intro x hx y hy cx cy
  have eq:=(ZMod.intCast_eq_intCast_iff _ _ p).mp ((fixed x hx cx).trans (fixed y hy cy).symm)
  obtain ⟨c,hc⟩:=Int.modEq_iff_dvd.mp eq
  refine ⟨c,?_⟩
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (prime p).ne_zero)
  rw [←dy lip]
  linear_combination rep _ (put_lt i hx) cx - rep _ (put_lt i hy) cy + (p:ℤ)^d*hc

#print axioms Blank.down

end Depth

end Torus.Pencil.Arbor
