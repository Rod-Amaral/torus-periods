import TorusFiveArborSixthArea
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Sixth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

def fee (z:ℕ→ℤ) (i l s:T):ℕ:=
  ∑y∈range (3^3),if l≠i ∧ matchAt 3 1 0 s ((put l y:ℤ)-put i 0) (z (put l y)-z (put i 0))
    then (1:ℕ) else 0

theorem fees (z:ℕ→ℤ) (li:l≠i) (mi:m≠i) (ml:m≠l) (s:T):
    fee z i l s+fee z i m s≤cross 3 1 s z i 0:=by
  rw [cross,three i l m li.symm mi.symm ml.symm,
    sum_insert (by simp [li.symm,mi.symm]),sum_insert (by simp [ml.symm]),sum_singleton]
  exact Nat.le_add_left _ _

theorem Slice.money (D:Slice z r) (li:l≠i):
    27≤sizeAt z (z (put i 0)) l+fee z i l 1+fee z i l 2:=by
  unfold sizeAt fee
  rw [←sum_add_distrib,←sum_add_distrib]
  apply le_trans (show 27≤∑_∈range (3^3),1 by simp)
  apply sum_le_sum
  intro y hy
  by_cases X:z (put l y)≡z (put i 0) [ZMOD (3:ℤ)^2]
  · rw [ite_eq_left X]
    omega
  have B:=fixed_low D.H.lip D.flat 3 _ (put_lt i (by decide:0<3^3)) _ (put_lt l (mem_range.mp hy))
  obtain ⟨s,S,U⟩:=nextMatch li (d:=1) (Int.modEq_iff_dvd.mpr B) (fun h=>X h.symm)
  have L:=U 0 y _ _ (Int.ModEq.refl _) (Int.ModEq.refl _)
  rcases cases3 s with e|rfl|rfl
  · contradiction
  · simp only [li,L,ne_eq,not_false_eq_true,true_and,↓reduceIte];omega
  simp only [li,L,ne_eq,not_false_eq_true,true_and,↓reduceIte];omega

theorem Slice.active (D:Slice z r) (i:T):Active (root 3 (child z i)):=by
  by_contra v
  obtain ⟨l,m,li,mi,ml⟩:∃l m:T,l≠i ∧ m≠i ∧ m≠l:=
    (by decide:∀i:T,∃l m:T,l≠i ∧ m≠i ∧ m≠l) i
  have Q:Prefix 3 3 1 (child z i):=fixed_low (Lip.sub D.H.lip i) v 2
  have A:sizeAt z (z (put i 0)) i=27:=by
    unfold sizeAt
    have J (x:ℕ) (hx:x<3^3):z (put i x)≡z (put i 0) [ZMOD (3:ℤ)^2]:=
      Q.mod_put D.H.lip hx (by decide)
    rw [sum_congr rfl (g:=fun _=>1) (fun x hx=>ite_eq_left (J x (mem_range.mp hx)))]
    simp
  have Y:=D.outside li mi ml A
  have B:=(fees z li mi ml 1).trans (D.nine Q (by decide))
  have C:=(fees z li mi ml 2).trans (D.nine Q (by decide))
  have E:=D.money li
  have F:=D.money mi
  omega

#print axioms Slice.active

end Sixth

end Torus.Pencil.Trio.Reach
