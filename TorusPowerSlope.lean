import TorusTransfer

/-! Any difference nonzero modulo q can be inverted modulo an arbitrary power. -/
namespace Torus.Tall
variable {q a n : ℕ} {ι : Type}

theorem shift (hq : q.Prime) (ha : 0 < a) {u v : ℤ} (hne : ¬u ≡ v [ZMOD q])
    (x y : ZMod (q^a)) : ∃ c : ZMod (q^a), x - c*u = y - c*v := by
  let z := v-u
  let d : ℤ := ↑(q^a : ℕ)
  have he : z.gcd d = 1 := by
    have nd : ¬ (q:ℤ) ∣ z := fun h => hne (Int.modEq_iff_dvd.mpr h)
    simpa [d] using Shear.gcd_at (x:=z) hq ha (by simp) (by simpa using nd)
  have hz : z * z.gcdA d + d * z.gcdB d = 1 := by rw [← Int.gcd_eq_gcd_ab,he]; rfl
  have inv : ((v:ZMod (q^a))-u) * ↑(z.gcdA d) = 1 := by
    have hi := congrArg (fun t : ℤ => (t : ZMod (q^a))) hz
    have dz : (d : ZMod (q^a)) = 0 := by
      unfold d
      rw [Int.cast_natCast, ZMod.natCast_self]
    have zz : (z : ZMod (q^a)) = (v : ZMod (q^a))-u := Int.cast_sub _ _
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_one,dz,zz,zero_mul,add_zero] using hi
  refine ⟨(y-x)*↑(z.gcdA d),?_⟩
  linear_combination (y-x)*inv

def part (V : Finset ι) (w : ι → ZMod n) (d : ZMod n) :=
  V.filter (fun i => w i = d)

theorem mem_part {V : Finset ι} {w : ι → ZMod n} {d : ZMod n} {i : ι} :
    i ∈ part V w d ↔ i ∈ V ∧ w i = d := Finset.mem_filter

/-- All points with a fixed value of x - c d belong to a cyclic coset,
where d is the next digit after a common prefix of modulus m. -/
theorem tilt {b : ℕ} [NeZero n] (f : ι → Point) (V : Finset ι) (m : ℤ)
    (base : ∀ i ∈ V, ∀ j ∈ V, (f i).2 ≡ (f j).2 [ZMOD m])
    (c e : ZMod n) :
    let w : ι → ZMod n := fun i => (f i).1 - c * ↑((f i).2 / m)
    ∀ i ∈ part V w e, ∀ j ∈ part V w e, ∀ l ∈ part V w e,
      Line n b (f i) (f j) (f l) := by
  intro w i hi j hj l hl
  have move (t) (ht : t ∈ part V w e) :
      ∃ a : ℤ, (f t).1 - (f i).1 ≡ a*c.val [ZMOD n] ∧ (f t).2 - (f i).2 = a*m := by
    have hh := (mem_part.mp ht).2.trans (mem_part.mp hi).2.symm
    have eq := base t (mem_part.mp ht).1 i (mem_part.mp hi).1
    have et := Int.emod_add_mul_ediv (f t).2 m
    rw [show (f t).2 % m = (f i).2 % m from eq] at et
    refine ⟨(f t).2 / m - (f i).2 / m,?_,?_⟩
    · rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,
        ZMod.natCast_zmod_val,Int.cast_sub,Int.cast_sub]
      unfold w at hh
      linear_combination hh
    · linear_combination (Int.emod_add_mul_ediv (f i).2 m) - et
  obtain ⟨a,ax,ay⟩ := move j hj
  obtain ⟨b,bx,by'⟩ := move l hl
  exact ⟨a,b,c.val,m,ax,by rw [ay],bx,by rw [by']⟩



end Torus.Tall
