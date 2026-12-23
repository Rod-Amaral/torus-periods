import TorusFiveArborPanelArc
namespace Torus.Chain.Panel
open Finset Torus.Tree Torus.Pencil Torus.Square
open scoped Classical
variable {p n t d : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i j k x y w r a b c : ZMod p}

variable {f g : ZMod p → ZMod p} {S T:Finset (ZMod p)}

def face (d:ℕ) (z:ℕ→ℤ) (i x:ZMod p) : ZMod p := ((entry z i x/(p:ℤ)^d:ℤ):ZMod p)

def Same (d:ℕ) (z:ℕ→ℤ) (i x j y:ZMod p): Prop := (p:ℤ)^d ∣ entry z j y-entry z i x

theorem Same.hits (D:Same d z i x j y) :
    Hits d (entry z j y-entry z i x) (face d z j y-face d z i x) := by
  obtain ⟨u,Q⟩:=D
  refine ⟨u,Q,?_⟩
  have E:entry z j y=entry z i x+(p:ℤ)^d*u:=by linear_combination Q
  have N: (p:ℤ)^d≠0:=pow_ne_zero d (Int.natCast_ne_zero.mpr (prime p).ne_zero)
  rw [face,face,E,Int.add_mul_ediv_left _ _ N,Int.cast_add,add_sub_cancel_left]

theorem Same.succ (D:Same d z i x j y) (K:face d z j y=face d z i x) :
    Same (d+1) z i x j y := by
  obtain ⟨u,Q,E⟩:=D.hits
  rw [K,sub_self,ZMod.intCast_zmod_eq_zero_iff_dvd] at E
  rw [Same,Q,pow_succ]
  exact mul_dvd_mul_left _ E

theorem Same.along (D:Same d z i x j y) (L:face d z j y-face d z i x=r*(j-i)) :
    Hits d (entry z j y-entry z i x) (r*(j-i)) := by
  rw [←L]
  exact D.hits

theorem separated (Q:Short p 2 (d+1) z) (J:j≠i) (D:Same d z i x j y) :
    face d z j y ≠ face d z i x := by
  intro E
  have U:Exact p 0 ((put j y.val:ℤ)-put i x.val) := by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa only [Int.cast_natCast,put_cast] using J.symm
  exact Q _ (small i x) _ (small j y) 0 (by decide) U (by
    rw [zero_add];exact D.succ E)

theorem separate (Q:Short p 2 (d+1) z) (N:y≠x) (D:Same (d+1) z i x i y) :
    face (d+1) z i y ≠ face (d+1) z i x := by
  intro E
  have V:¬(p:ℤ)∣(y.val:ℤ)-x.val:=by
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa using N.symm
  have U:Exact p 1 ((put i y.val:ℤ)-put i x.val) := by
    have B:(put i y.val:ℤ)-put i x.val=(p:ℤ)*(↑y.val-↑x.val):=by
      simp only [put, Nat.cast_add,Nat.cast_mul]
      ring
    rw [Exact,B,pow_succ' _ 1,pow_one,Int.mul_dvd_mul_iff_left
      (Int.natCast_ne_zero.mpr (prime p).ne_zero)]
    exact ⟨dvd_mul_right _ _,V⟩
  apply Q _ (small i x) _ (small i y) 1 (by decide) U
  rw [show 1+(d+1)=d+1+1 by omega]
  exact D.succ E

end Torus.Chain.Panel
