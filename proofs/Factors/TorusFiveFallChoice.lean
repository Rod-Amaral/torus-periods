import TorusFiveBridgeWide
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

theorem Feasible.spare_below (h : Feasible p (a+3) (n+3) z)
    (i j : F) (q : Quiet p (a+1) (child (child z i) j))
    {l:F} (li : l≠i) (same : root p z l=root p z i)
    {y:ℕ} (hy : y<p^(a+2))
    (v : (child z l y : F)≠root p (child z i) j) :
    Quiet p (a+1) (nextGraph p (a+1) (child z i) j) := by
  let r : F := ((child z l y : F)-root p (child z i) j)/(l-i)
  have nr : r≠0 := div_ne_zero (sub_ne_zero.mpr v) (sub_ne_zero.mpr li)
  have c := (h.restrict i).compress j q
  apply spare c.lip (limited c.free) nr
  intro x hx
  have pos : 0 < cross (a+2) 1 r z i (put j x) := by
    by_contra! no
    apply no_match li hy (Nat.eq_zero_of_le_zero no)
    apply first_match h.lip same
    rw [residue (Lip.sub h.lip i)]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm
  have le := load_any (d:=1) h.free (put_lt i (put_lt j hx)) nr
  rw [load_step h.lip,load_step (Lip.sub h.lip i),
    shift_load (Lip.sub (Lip.sub h.lip i) j) q 0 r hx,
    pow_succ' p (a+1),pow_succ' p a] at le
  by_contra! ge
  have lower := Nat.mul_le_mul_left p (Nat.mul_le_mul_left p ge)
  unfold nextGraph at lower
  rw [mul_add] at le
  omega

theorem Feasible.double_cut (h : Feasible p (a+3) (n+4) z)
    {i j l : F} (act : Active (root p (child z i)))
    (li : l≠i) (same : root p z l=root p z i)
    {y:ℕ} (hy : y<p^(a+2))
    (v : (child z l y : F)≠root p (child z i) j) :
    Feasible p (a+1) n (Torus.Tree.cut p (a+1) (nextGraph p (a+1) (child z i) j)) := by
  have r := h.restrict i
  have q := no_second r.lip r.free act j
  exact (r.compress j q).cut (h.spare_below i j q li same hy v)

#print axioms Feasible.spare_below
#print axioms Feasible.double_cut
end Torus.Pencil
