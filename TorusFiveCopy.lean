import TorusFiveSeparate

/-! Recover the indexed graph and keep track of every table entry. -/
namespace Torus.Pencil
open Finset Torus.Tree
variable {p a : ℕ} [Fact p.Prime]

theorem realize_copy (ha : 0 < a) {T : Table p a} (h : Valid T) : ∃ z, Critical p a z ∧ ∀ x : Fin (p^a), z x.val = ((T x).val:ℤ) := by
  let w (x : ℕ) : Fin (p^a) := ⟨x%p^a,Nat.mod_lt _ (Nat.pow_pos (prime p).pos)⟩
  let z (x : ℕ) := ((T (w x)).val:ℤ)
  have hz : Lip p z := by
    intro k x y hd
    by_cases hk : a ≤ k
    · have eq : w x = w y := Fin.ext (Digits.mod_nat.mp ((pow_dvd_pow _ hk).trans hd))
      simp [z,eq]
    apply h.1 ⟨k,by omega⟩ (w x) (w y)
    rw [Digits.mod_nat]
    change x%p^a%p^k = y%p^a%p^k
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega : k ≤ a)),
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega : k ≤ a))]
    exact Digits.mod_nat.mp hd
  refine ⟨z,⟨hz,?_⟩,?_⟩
  swap
  ·
    intro x
    have e : w x.val=x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
    exact congrArg (fun i => ((T i).val:ℤ)) e
  intro x hx i hi j hj xi xj ij line
  obtain ⟨d,t,hd,fi,fj⟩ := direction_of_line ha hz hx hi xi line
  have vx : (w x).val = x := Nat.mod_eq_of_lt hx
  have vi : (w i).val = i := Nat.mod_eq_of_lt hi
  have vj : (w j).val = j := Nat.mod_eq_of_lt hj
  apply h.2 (w x) (w i) (w j)
    (fun e => xi (vx.symm.trans ((congrArg Fin.val e).trans vi)))
    (fun e => xj (vx.symm.trans ((congrArg Fin.val e).trans vj)))
    (fun e => ij (vi.symm.trans ((congrArg Fin.val e).trans vj)))
    ⟨d,Nat.lt_succ_iff.mpr hd.1⟩ ⟨t,hd.2.1⟩ hd.2.2
  · rw [vi,vx]; exact fi
  rw [vj,vx];exact fj

#print axioms realize_copy
end Torus.Pencil

namespace Torus.Five.Profile
open Torus.Pencil Torus.Tree
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {z : ℕ → ℤ}

theorem put_small (i k : K) : put i k.val < 5^2 :=
  put_lt (a:=1) i (ZMod.val_lt k)

theorem row_constant (h : Critical 5 3 z)
    (copy : ∀ x : I, z x.val = ((T x).val:ℤ)) (act : Active (root 5 z))
    (x i k : K) :
    ((T (index x i k)).val:ℤ) ≡ (T (index x i 0)).val [ZMOD 125] := by
  have q := no_second (p:=5) (a:=2) h.lip h.free act x
  have div : (5:ℤ)^1 ∣ (put i (0:K).val:ℤ)-put i k.val := by
    exact ⟨-(k.val:ℤ),by simp [put]⟩
  obtain ⟨b,hb⟩ := Quiet.deep (Lip.sub h.lip x) q (put_small i k) (put_small i 0) div
  rw [← copy,← copy,Int.modEq_iff_dvd]
  change (125:ℤ) ∣ z (put x (put i (0:K).val))-z (put x (put i k.val))
  rw [digit_div h.lip,digit_div h.lip]
  exact ⟨b,by linear_combination 5*hb⟩

theorem lock_pair (h : Critical 5 3 z)
    (copy : ∀ x : I, z x.val = ((T x).val:ℤ)) (act : Active (root 5 z))
    (x u : K) (eq : root 5 z u=root 5 z x) :
    same T 0 u (z (put x 0)) := by
  intro i k
  have q := no_second (p:=5) (a:=2) h.lip h.free act x
  have e := first_lock (p:=5) (a:=0) (by decide) h q eq (by decide : 0<5^(0+2)) (put_small i k)
  rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at e
  obtain ⟨b,hb⟩ := e
  rw [← copy,Int.modEq_iff_dvd]
  change (25:ℤ) ∣ z (put x 0)-z (put u (put i k.val))
  rw [digit_div h.lip,digit_div h.lip,eq]
  exact ⟨b,by linear_combination 5*hb⟩

#print axioms row_constant
#print axioms lock_pair
end Torus.Five.Profile
