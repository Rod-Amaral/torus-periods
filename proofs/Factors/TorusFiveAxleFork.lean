import TorusFiveAxleSum
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

structure BinaryFork (a n:ℕ) (z:ℕ→ℤ) : Prop where
  ok : Feasible 2 (a+2) n z
  flat : Prefix 2 (a+2) 1 z
  mid : UniformAt (a+1) 1 (2^a) z
  move : ¬ Prefix 2 (a+2) 2 z

theorem BinaryFork.alternates (h:BinaryFork a n z) (i:ZMod 2) :
    ¬(4:ℤ)∣z (put i 1)-z (put i 0) := by
  obtain ⟨f,v⟩ := h.flat.tint
  have g := h.mid.both (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (Nat.lt_succ_self _))
    v h.ok.lip (v.moves h.move) i
  have first : First 2 a (f ∘ put i) := by
    intro l y hy
    apply (v.diff (put_lt i (put_lt l hy)) (put_lt i (put_lt l (by positivity:0<2^a)))).mpr
    apply h.ok.lip
    rw [dx,dx]
    exact ⟨-(y:ℤ),by norm_num;ring⟩
  obtain ⟨j,l,e⟩ := first.shift g
  have neq : j≠l := by rintro rfl;exact e rfl
  have u := v.diff (put_lt i (by positivity:0<2^(a+1))) (put_lt i (by
    exact Nat.one_lt_pow (Nat.succ_ne_zero a) (by decide) : 1<2^(a+1)))
  intro d
  have eq := u.mpr d
  rcases (by decide : ∀ j l:ZMod 2, j≠l → j=0 ∧ l=1 ∨ j=1 ∧ l=0) j l neq with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e eq
  exact e eq.symm

theorem BinaryFork.active (h:BinaryFork a n z) (i:ZMod 2) : Active (root 2 (child z i)) := by
  refine ⟨0,bit,?_⟩
  rw [ne_eq,root,root,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
  intro d
  apply h.alternates i
  rw [dy h.ok.lip]
  exact mul_dvd_mul_left _ d

theorem BinaryFork.steady (h:BinaryFork a n z) (i l:ZMod 2) (hy:y<2^a) :
    (8:ℤ) ∣ z (put i (put l y))-z (put i (put l 0)) := by
  have g := h.ok.subtree i
  have q := no_second g.lip g.free (h.active i) l
  have e := q.deep (Lip.sub g.lip l) (by positivity:0<2^a) hy (k:=0) (by simp)
  rw [dy h.ok.lip,dy g.lip]
  change (2:ℤ)*(2*2) ∣ _
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ e)

theorem BinaryFork.even (h:BinaryFork a n z) :
    (2:ℤ)∣z 1-z 0 ∧ (2:ℤ)∣z 2-z 0 ∧ (2:ℤ)∣z 3-z 0 := by
  have pos : 4≤2^(a+2) := Nat.pow_le_pow_right (by decide:0<2) (show 2≤a+2 by omega)
  exact ⟨h.flat 0 (by omega) 1 (by omega),h.flat 0 (by omega) 2 (by omega),
    h.flat 0 (by omega) 3 (by omega)⟩

#print axioms BinaryFork.alternates
#print axioms BinaryFork.steady
end Torus.Pencil
