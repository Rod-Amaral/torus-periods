import TorusFiveScaleLower
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
open scoped Classical

def heightIndex (m:ℕ) := Nat.log 32 (Nat.log 2 m)

noncomputable def exponent (m:ℕ) := Nat.clog m (exactFormula m)

theorem exponent_iff (hm:1<m) : exponent m ≤ K ↔ ∃ P:ℕ, SetPeriod m P ∧ P ≤ m^K := by
  rw [exponent,Nat.clog_le_iff_le_pow hm]
  exact ⟨fun h => ⟨_,(all_widths _ hm).1.1,h⟩,
    fun ⟨_,hp,h⟩ => ((all_widths _ hm).1.2 hp).trans h⟩

theorem index_le (h:scaleTop t≤m) : t≤heightIndex m :=
  Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide) h)

theorem index_bounds (hm:1<m) : scaleTop (heightIndex m) ≤ m ∧ m < scaleTop (heightIndex m + 1) := by
  have pos := Nat.log_pos (by decide : 1<2) (show 2≤m from hm)
  constructor
  · exact (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.pow_log_le_self 32 pos.ne')).trans (Nat.pow_log_le_self _ (by omega))
  exact (Nat.lt_pow_succ_log_self (by decide : 1<2) m).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.lt_pow_succ_log_self (by decide : 1<32) (Nat.log 2 m)))

theorem index_mono {a b:ℕ} (h:a≤b) : heightIndex a≤heightIndex b :=
  Nat.log_mono_right (Nat.log_mono_right h)

theorem index_near (hn:1<N) (h:N≤m^2) : heightIndex N ≤ heightIndex m + 1 := by
  have v := (index_bounds hn).1.trans h
  have hi : (scaleTop (heightIndex N-1))^2≤scaleTop (heightIndex N) ∨ heightIndex N=0 := by
    by_cases hz:heightIndex N=0
    · exact Or.inr hz
    left
    unfold scaleTop
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.mul_le_mul_left _ (by decide : 2≤32)).trans_eq (by rw [←pow_succ,Nat.sub_add_cancel (by omega)])
  rcases hi with lt|eq
  · have g := index_le ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (lt.trans v))
    omega
  omega

theorem index_much (pd:1<D) (h:scaleTop (130*D)≤N) : D^2≤N ∧ 1<N ∧ 130*D≤heightIndex N := by
  have g := (power_ready pd le_rfl h).1
  exact ⟨g,(pd.trans_le (Nat.le_pow (by decide:0<2))).trans_le g,index_le h⟩

#print axioms exponent_iff
#print axioms index_near
end Torus.Distribution
