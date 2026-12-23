import TorusFiveFallChoice
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

theorem quiet_of_gap (lip : Lip p z) (flat : ¬Active (root p z)) {r : F}
    (absent : ∀ x < p^a, load a 1 r z x=0) : Quiet p a z := by
  induction a generalizing z with
  | zero => exact zero_quiet p z
  | succ a ih =>
    have zero {i:F} {x:ℕ} (hx : x<p^a) : cross a 1 r z i x=0 :=
      Nat.eq_zero_of_add_eq_zero_right (by rw [←load_step lip,absent _ (put_lt i hx)])
    let g (i:F) (x:ℕ) := (child z i x:F)-r*i
    have sep {i l:F} {x y:ℕ} (hx : x<p^a) (hy : y<p^a)
        (eq : g l y=g i x) : l=i := by
      by_contra ne
      apply no_match ne hy (zero hx)
      apply first_match lip (by by_contra v;exact flat ⟨l,i,v⟩)
      unfold g at eq
      linear_combination eq
    have pos := Nat.pow_pos (prime p).pos (n:=a)
    have inj : Function.Injective (fun i => g i 0) := fun _ _ e => sep pos pos e
    have fixed (i:F) (x:ℕ) (hx:x<p^a) : (child z i x:F)=child z i 0 := by
      obtain ⟨l,e⟩ := (Finite.injective_iff_surjective.mp inj) (g i x)
      have li : l=i := sep hx pos e
      subst l
      exact sub_left_inj.mp e.symm
    apply all_quiet lip flat
    intro i
    cases a with
    | zero => exact zero_quiet _ _
    | succ a =>
      apply ih (lip.sub i)
      · rintro ⟨s,t,ne⟩
        have hn := Nat.pow_pos (prime p).pos (n:=a)
        apply ne
        rw [←residue (lip.sub i) s 0,←residue (lip.sub i) t 0,
          fixed i _ (put_lt s hn),fixed i _ (put_lt t hn)]
      intro x hx
      have e := absent _ (put_lt i hx)
      rw [load_step lip,zero hx,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left (prime p).ne_zero

#print axioms quiet_of_gap
end Torus.Pencil
