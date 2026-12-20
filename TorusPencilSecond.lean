import TorusPencilLock

/-! A second successive quiet restriction propagates one digit farther
even across different first branches. -/
namespace Torus.Pencil
open Finset Torus.Tree
variable {p a : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

theorem cross_diff (ho : 2 < p) (h : Critical p (a+3) z) {i l : ZMod p}
    (q : Quiet p (a+2) (child z i)) (same : root p z l = root p z i)
    {x y : ℕ} (hx : x < p^(a+2)) (hy : y < p^(a+2)) :
    z (put l y)-z (put i x) =
    (p:ℤ)^2*(nextGraph p (a+2) z l y - nextGraph p (a+2) z i x) := by
  have eq := first_lock ho h q same hx hy
  rw [ZMod.intCast_eq_intCast_iff] at eq
  have e : child z l y % p = child z i x % p := eq
  rw [digit_div h.lip l,digit_div h.lip i,same,add_sub_add_left_eq_sub,← mul_sub,sq,
    mul_assoc]
  congr 1
  unfold nextGraph Torus.Tree.cut
  rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  linear_combination e - Int.emod_add_mul_ediv (child z l y) p +
    Int.emod_add_mul_ediv (child z i x) p

theorem two_isolate (ho : 2 < p) (h : Critical p (a+4) z) {i j : ZMod p}
    (q : Quiet p (a+3) (child z i))
    (q' : Quiet p (a+2) (child (nextGraph p (a+3) z i) j))
    {r : ZMod p} (hr : r ≠ 0) :
    ∃ x < p^(a+2), cross (a+3) 2 r z i (put j x) = 0 := by
  have c := reduce h i q
  obtain ⟨x,hx,hf⟩ := fill ho (reduce c j q') hr
  have le := load_any (d:=2) h.free (put_lt i (put_lt j hx)) hr
  rw [load_step h.lip,shift_load (Lip.sub h.lip i) q 1 r (put_lt j hx)] at le
  change _ + p * load (a+3) 1 r (nextGraph p (a+3) z i) (put j x) ≤ _ at le
  rw [load_step c.lip,shift_load (Lip.sub c.lip j) q' 0 r hx] at le
  unfold nextGraph at hf le
  rw [hf,pow_succ' p (a+2),pow_succ' p (a+1),mul_add] at le
  exact ⟨x,hx,by omega⟩

theorem second_lock (ho : 2 < p) (h : Critical p (a+4) z) {i j l : ZMod p}
    (q : Quiet p (a+3) (child z i))
    (q' : Quiet p (a+2) (child (nextGraph p (a+3) z i) j))
    (li : l ≠ i) (same : root p z l = root p z i)
    {y : ℕ} (hy : y < p^(a+3)) :
    (nextGraph p (a+3) z l y : ZMod p) = root p (nextGraph p (a+3) z i) j := by
  let w := nextGraph p (a+3) z
  by_contra ne
  let r : ZMod p := ((w l y : ZMod p) - root p (w i) j)/(l-i)
  have nr : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li)
  obtain ⟨x,hx,zero⟩ := two_isolate ho h q q' nr
  apply no_match li hy zero
  rw [matchAt,cross_diff ho h q same (put_lt j hx) hy,mul_assoc,
    show 0+1+2=2+1 by decide,pow_add,pow_one]
  apply Int.ModEq.mul_left'
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
    ZMod.natCast_zmod_val,residue (reduce h i q).lip]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

/-- At four or more input digits, an active first digit and an active
second reduced digit require a singleton first fiber. -/
theorem singleton (ho : 2 < p) (h : Critical p (a+4) z)
    (act : Active (root p z)) {i : ZMod p}
    (act' : Active (root p (nextGraph p (a+3) z i))) {l : ZMod p}
    (same : root p z l = root p z i) : l = i := by
  by_contra li
  have q := no_second h.lip h.free act i
  have c := reduce h i q
  have lock (j : ZMod p) := second_lock ho h q (no_second c.lip c.free act' j)
    li same (Nat.pow_pos (prime p).pos)
  obtain ⟨j,k,jk⟩ := act'
  exact jk ((lock j).symm.trans (lock k))

#print axioms second_lock
#print axioms singleton
end Torus.Pencil
