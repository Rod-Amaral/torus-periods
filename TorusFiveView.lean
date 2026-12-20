import TorusFiveColumns

/-! A direct link between the bounded table condition and projected lines.
    Write the horizontal step as 5^j and fix w lower slope digits with j+w=2. -/
namespace Torus.Five
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev I := Fin (5^3)
abbrev Data := Table 5 3

structure View (T : Data) where
  pts : Finset I
  X : I → ℤ
  Y : I → ℤ
  j : ℕ
  w : ℕ
  S : ℕ
  d : ℕ
  width : j+w = 2
  range : S < 5^w
  level : d ≤ 3
  step : ∀ x ∈ pts, ∀ i ∈ pts, (i.val:ℤ)-x.val = 5^j*(X i-X x)
  lift : ∀ x ∈ pts, ∀ i ∈ pts,
    ((T i).val:ℤ)-(T x).val =
      5^d*S*((i.val:ℤ)-x.val) + 5^(d+2)*(Y i-Y x)

variable {T : Data}

def View.dir (V : View T) (s : K) := V.S + 5^V.w*s.val

theorem View.small (V : View T) (s : K) : V.dir s < 5^3 := by
  have sv : s.val < 5 := ZMod.val_lt s
  have q : V.w ≤ 2 := by have := V.width;omega
  have aux : V.dir s < 5^(V.w+1) := by
    have hs := Nat.mul_le_mul_left (5^V.w) (show s.val ≤ 4 by omega)
    rw [pow_succ]
    unfold dir
    have := V.range
    omega
  exact aux.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem View.hit (V : View T) {x i : I} (hx : x ∈ V.pts) (hi : i ∈ V.pts)
    (s : K) (onLine : (V.Y i:K)-V.Y x = s*((V.X i:K)-V.X x)) :
    fits 5 3 V.d (V.dir s) ((i.val:ℤ)-x.val) (((T i).val:ℤ)-(T x).val) := by
  have eq : V.Y i-V.Y x ≡ (s.val:ℤ)*(V.X i-V.X x) [ZMOD (5:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 5).mp
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] using onLine
  have h : (5:ℤ)^(V.d+2)*(V.Y i-V.Y x) ≡
      5^(V.d+2)*((s.val:ℤ)*(V.X i-V.X x)) [ZMOD (5:ℤ)^(V.d+2)*5] :=
    Int.ModEq.mul_left' eq
  rw [fits,V.lift x hx i hi,V.step x hx i hi]
  norm_num only [Nat.cast_ofNat]
  unfold dir
  push_cast
  rw [show 3 + V.d = V.d+2+1 by omega,pow_succ _ (V.d+2)]
  apply (h.add_left _).trans
  unfold Int.ModEq
  apply congrArg (· % ((5:ℤ)^(V.d+2)*5))
  have ee : (5:ℤ)^V.j * 5^V.w = 5^2 := by rw [← pow_add,V.width]
  rw [pow_add]
  linear_combination -(5:ℤ)^V.d*s.val*(V.X i-V.X x)*ee

theorem View.separate (V : View T) (ht : Valid T) (s : K) (ok : ¬ 5 ∣ V.dir s ∨ V.d=3)
    {x i j : I} (hx : x ∈ V.pts) (hi : i ∈ V.pts) (hj : j ∈ V.pts) (xi : x ≠ i) (xj : x ≠ j)
    (a : (V.Y i:K)-V.Y x = s*((V.X i:K)-V.X x))
    (b : (V.Y j:K)-V.Y x = s*((V.X j:K)-V.X x)) : i = j := by
  by_contra ne
  exact ht.2 x i j xi xj ne ⟨V.d,Nat.lt_succ_iff.mpr V.level⟩ ⟨V.dir s,V.small s⟩ ok
    (V.hit hx hi s a) (V.hit hx hj s b)

#print axioms View.separate
end Torus.Five
