import TorusFiveShadeStep
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i j l C B:ZMod p} {A N:ℕ} {Z:ℕ→ℤ} {f:ℕ→ZMod p}

theorem small_solid (hz:Lip p z) (live:¬Quiet p (a+1) z) (hd:0<d)
    (v:PartialPrefix p (a+1) d z f C) (s:Solid p (a+1) f C)
    (small:∀x<p^(a+1),f x=C → 2*p*load (a+1) d r z x≤p^a) : False := by
  have B:Prefix p (a+1) d z:=fun _ hx _ hy=>v _ hx (s _ hx) _ hy (s _ hy)
  have L:=B.gap hz (r:=r) (by
    intro x hx
    have g:=small x hx (s _ hx)
    rw [mul_comm 2 p,mul_assoc] at g
    by_contra! e
    have:=Nat.mul_le_mul_left p e
    have ep:=Nat.mul_lt_mul_of_pos_right (prime p).one_lt (Nat.pow_pos (prime p).pos (n:=a))
    omega)
  cases d with
  | zero=>omega
  | succ k=>exact live (prefix_quiet hz B L)


theorem Canopy.forces (odd:2<p) (h:Feasible p A N Z) (le:N≤2*A+1)
    (u:Below p A N Z (a+1) n z) (live:¬Quiet p (a+1) z)
    (tree:Canopy p C (a+1) f) (hd:0<d) (v:PartialPrefix p (a+1) d z f C)
    (small:∀x<p^(a+1),f x=C → 2*p*load (a+1) d r z x≤p^a) : False := by
  induction a generalizing n z f with
  | zero=>
    cases tree with
    | base s=>exact small_solid (u.valid h).lip live hd v s small
  | succ a ih=>
    have H:=u.valid h
    cases tree with
    | base s=>exact small_solid H.lip live hd v s small
    | step many i recu =>
      obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero
        (show n≠0 by have:=H.high_odd odd;omega)
      have flat:¬Active (root p z):=by
        rintro ⟨j,l,ne⟩
        obtain ⟨x,hx,c⟩:=(many j).present
        obtain ⟨y,hy,b⟩:=(many l).present
        apply ne
        rw [←residue H.lip j x,←residue H.lip l y,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
        exact (dvd_pow_self _ hd.ne').trans (v _ (put_lt j hx) c _ (put_lt l hy) b)
      refine ih (u.branch i) (u.no_exit odd h le live flat i) recu
        (v.step H.lip many small i) ?_
      intro x hx e
      have g:=small _ (put_lt i hx) e
      rw [load_step H.lip,mul_add,mul_left_comm (2*p) p,pow_succ' p a] at g
      exact Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans g) (prime p).pos

#print axioms Canopy.forces

end Torus.Pencil
