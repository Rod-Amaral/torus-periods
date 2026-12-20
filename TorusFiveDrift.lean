import TorusFivePrefix

/-! A valid table cannot have a constant third digit on even one input block
    if the first two digits are constant throughout the table. -/
namespace Torus.Pencil
open Finset Torus.Tree
variable {p a : ℕ} [Fact p.Prime]

theorem realize_range (ha : 0 < a) {T : Table p a} (h : Valid T) : ∃ z, Critical p a z ∧ ∀ x : ℕ, ∃ y : Fin (p^a), z x = ((T y).val:ℤ) := by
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
  refine ⟨z,⟨hz,?_⟩,fun x => ⟨w x,rfl⟩⟩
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

theorem varies_global (ho : 2 < p) {T : Table p (a+2)} (ht : Valid T) (c : ℤ)
    (all : ∀ i, ((T i).val:ℤ) ≡ c [ZMOD (p:ℤ)^(a+2)]) : False := by
  obtain ⟨z,hz,mem⟩ := realize_range (by omega) ht
  have fixed (k : ℕ) : z k ≡ c [ZMOD (p:ℤ)^(a+2)] := by
    obtain ⟨y,e⟩ := mem k
    rw [e]
    exact all y
  obtain ⟨x,_,eq⟩ := fill ho hz (r:=1) one_ne_zero
  have q : load (a+2) 0 (1:ZMod p) z x = 0 := by
    apply sum_eq_zero
    intro y _
    apply sum_eq_zero
    intro j hj
    rw [ite_eq_right]
    rintro ⟨ex,m⟩
    apply ex.2
    have one : (1:ZMod p).val = 1 := ZMod.val_one p
    rw [matchAt,pow_zero,one,Nat.cast_one,one_mul,one_mul,add_zero] at m
    have e := (fixed y).trans (fixed x).symm
    exact m.dvd_iff.mp ((pow_dvd_pow _ (show j+1 ≤ a+2 from mem_range.mp hj)).trans
      (Int.modEq_iff_dvd.mp e.symm))
  exact (pow_ne_zero _ (prime p).ne_zero) (eq.symm.trans q)

#print axioms varies_global
end Torus.Pencil

namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {x : K} {a : ℤ}

theorem varies_third125 (ht : Valid T)
    (low : ∀ y, ((T y).val:ℤ) ≡ a [ZMOD 25]) (x : K) (c : ℤ) :
    ∃ i k, ¬ ((T (index x i k)).val:ℤ) ≡ c [ZMOD 125] := by
  by_contra! h
  have hx : same T 1 x c := h
  have e := (h 0 0).of_dvd (by decide : (25:ℤ) ∣ 125)
  have ac := (low (index x 0 0)).symm.trans e
  exact varies_global (p:=5) (a:=1) (by decide) ht c
    (fun y => propagate125 ht hx y ((low y).trans ac))

#print axioms varies_third125
end Torus.Five.Profile
