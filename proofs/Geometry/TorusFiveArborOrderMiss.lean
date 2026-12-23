import TorusFiveArborOrderSlice
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks
def Miss (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∀J,¬Peak p (a+1) J d z

theorem Miss.child (H:Lip p z) (M:Miss p (a+1) d z) (i:F):Miss p a d (Torus.Tree.child z i):=by
  intro J R
  have I:Within p a 0 1 z (Torus.Tree.child z i) i.val:=by
    refine ⟨by simpa using i.val_lt,?_⟩
    intro x _ y _
    rw [pow_one,zero_add,pow_one]
    exact dy H i x y
  have E:=R.up I
  rw [zero_add,Nat.one_add] at E
  exact M _ E

theorem flat_cross (P:Prefix p (a+1) d z) (B:Prefix p (a+1) (d+1) z)
    (nr:r≠0) (U:u<p^a):cross a d r z i u=0:=by
  obtain ⟨f,v⟩:=P.tint
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro y hy
  apply ite_eq_right
  rintro ⟨e,Q⟩
  have A:=(v.diff (put_lt i U) (put_lt l (mem_range.mp hy))).mpr
    (B _ (put_lt i U) _ (put_lt l (mem_range.mp hy)))
  have E:=matchRatio v U (mem_range.mp hy) Q
  exact mul_ne_zero nr (sub_ne_zero.mpr e) (E.symm.trans (sub_eq_zero.mpr A.symm))

theorem Miss.below (H:Feasible p (a+1) n z) (P:Prefix p (a+1) d z)
    (M:Miss p a d z) (nr:r≠0):∀x<p^(a+1),load (a+1) d r z x=0:=by
  induction a generalizing n z with
  | zero=>
    have B:Prefix p (0+1) (d+1) z:=by by_contra v;exact M 0 (start H P v)
    intro x hx
    obtain ⟨i,u,U,rfl⟩:=breakdown hx
    rw [load_step H.lip]
    rw [flat_cross P B nr U,zero_add]
    simp [load,wt]
  | succ a ih=>
    have B:Prefix p (a+2) (d+1) z:=by by_contra v;exact M 0 (start H P v)
    intro x hx
    obtain ⟨i,u,U,rfl⟩:=breakdown hx
    rw [load_step H.lip]
    rw [flat_cross P B nr U,zero_add]
    rw [ih ((H.raise_height (Nat.le_succ n)).restrict i) (B.down H.lip i) (M.child H.lip i) u U,mul_zero]

theorem Miss.silent (H:Feasible p (a+1) n z) (P:Prefix p (a+1) d z)
    (M:Miss p a d z):Silent p a (d+1) z:=
  prefixSilent H P one_ne_zero (M.below H P one_ne_zero)

#print axioms Miss.silent

end Orders

end Depth

end Torus.Pencil.Arbor
