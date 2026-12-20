import TorusPencilDirection

/-! A bounded congruence test, with no line or cap predicates in its input. -/
namespace Torus.Pencil
open Torus.Tree
variable {p a : ℕ} [Fact p.Prime]

abbrev Table (p a : ℕ) := Fin (p^a) → Fin (p^(2*a))

def Valid (T : Table p a) : Prop :=
  (∀ k : Fin a, ∀ x y : Fin (p^a), (p:ℤ)^k.val ∣ (y.val:ℤ)-x.val →
    (p:ℤ)^k.val ∣ ((T y).val:ℤ)-(T x).val) ∧
  ∀ x i j : Fin (p^a), x ≠ i → x ≠ j → i ≠ j →
    ∀ d : Fin (a+1), ∀ t : Fin (p^a), (¬ p ∣ t.val ∨ d.val = a) →
    fits p a d.val t.val ((i.val:ℤ)-x.val) (((T i).val:ℤ)-(T x).val) →
    ¬fits p a d.val t.val ((j.val:ℤ)-x.val) (((T j).val:ℤ)-(T x).val)

theorem tabulate {z : ℕ → ℤ} (hz : Critical p a z) : ∃ T : Table p a, Valid T := by
  let T (x : Fin (p^a)) : Fin (p^(2*a)) :=
    ⟨(z x.val : ZMod (p^(2*a))).val,ZMod.val_lt _⟩
  have eq (x : Fin (p^a)) : z x ≡ ((T x).val:ℤ) [ZMOD (p:ℤ)^(2*a)] := by
    rw [← Nat.cast_pow,← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact (ZMod.natCast_zmod_val _).symm
  refine ⟨T,?_,?_⟩
  · intro k x y h
    exact (((eq y).sub (eq x)).of_dvd
      (pow_dvd_pow _ (show k.val ≤ 2*a by omega))).dvd_iff.mp (hz.lip h)
  intro x i j xi xj ij d t ok fi fj
  have dd : d.val ≤ a := by omega
  have drop (u : Fin (p^a)) :=
    ((eq u).sub (eq x)).of_dvd (pow_dvd_pow _ (show a+d.val ≤ 2*a by omega))
  apply hz.free _ x.isLt _ i.isLt _ j.isLt (fun h => xi (Fin.ext h))
    (fun h => xj (Fin.ext h)) (fun h => ij (Fin.ext h))
  exact together (d:=d.val) (t:=t.val) ⟨dd,t.isLt,ok⟩ ((drop i).trans fi) ((drop j).trans fj)

theorem realize (ha : 0 < a) {T : Table p a} (h : Valid T) : ∃ z, Critical p a z := by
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
  refine ⟨z,hz,?_⟩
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

theorem finite_iff (ho : 2 < p) (ha : 2 ≤ a) :
    exactFormula (p^a) = p^(2*a+1) ↔ ∃ T : Table p a, Valid T := by
  rw [critical_iff ho ha]
  exact ⟨fun ⟨_,h⟩ => tabulate h,fun ⟨_,h⟩ => realize (by omega) h⟩

theorem finite125 :
    exactFormula 125 = 390625 ↔ ¬ ∃ T : Table 5 3, Valid T := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [width125_iff]
  exact not_congr ⟨fun ⟨_,h⟩ => tabulate h,fun ⟨_,h⟩ => realize (by decide) h⟩

#print axioms finite_iff
#print axioms finite125
end Torus.Pencil
