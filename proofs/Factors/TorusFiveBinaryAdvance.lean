import TorusFiveBinaryBudget
import TorusFiveBinaryMajority

namespace Torus.BinaryBudget
open Finset
variable {k a j n : ℕ} {S R : Finset (Fin k)} {f : Fin k → Point}

def opposite (f : Fin k → Point) (S R : Finset (Fin k)) :=
  ∀ i ∈ S, ∀ v ∈ R, ¬ (2:ℤ) ∣ (f v).2-(f i).2

theorem load (c : Cap (2^a) n f) (ha : 0<a) {u : Fin k}
    (away : ∀ i∈R, ¬(2:ℤ) ∣ (f i).2-(f u).2) :
    (∑ i ∈ R, long a (f u) (f i))=R.card ∧ R.card ≤ 2^a := by
  have far (i) (hi : i∈R) : long a (f u) (f i) = 1 :=
    lower (j:=0) ha (by simp) (by simp) (by simpa using away i hi)
  have eq : (∑ i ∈ R, long a (f u) (f i))=R.card := by
    rw [sum_congr rfl far];simp
  exact ⟨eq,eq.symm.le.trans (capacity c R (fun h => away u h (by simp)))⟩

theorem advance (c : Cap (2^a) n f) (hj : j<a) (sp : 0<S.card) (op : opposite f S R)
    (big : 2*2^a < 2*R.card + 2^j*S.card)
    (x : share (fun i => (f i).1) j S) (y : share (fun i => (f i).2) j S) :
    share (fun i => (f i).2) (j+1) S := by
  obtain ⟨T,ts,more,tight,apart⟩ := half sp y
  suffices S ⊆ T from fun i hi v hv => tight i (this hi) v (this hv)
  intro u hu
  by_contra no
  have out : u∉R := fun m => op u hu u m (by simp)
  have dis : Disjoint T R := disjoint_left.mpr fun i hi r => op i (ts hi) i r (by simp)
  have all := capacity c (T∪R) (u:=u) (by simp [no,out])
  rw [sum_union dis,(load c (by omega) (op u hu)).1] at all
  have fixed (v) (hv : v∈T) : long a (f u) (f v)=2^j := by
    apply lower hj (x u hu v (ts hv)) (y u hu v (ts hv))
    intro he
    exact apart v hv u hu no (by simpa using dvd_neg.mpr he)
  rw [sum_congr rfl fixed,sum_const,smul_eq_mul,mul_comm] at all
  have h := Nat.mul_le_mul_left (2^j) more
  rw [mul_left_comm] at h
  omega

theorem terminal (c : Cap (2^a) n f) (ha : 0<a) (rp : 0<R.card) (op : opposite f S R)
    (x : share (fun i => (f i).1) a S) (y : share (fun i => (f i).2) a S) :
    S.card≤1 := by
  apply card_le_one.mpr
  intro u hu v hv
  by_contra ne
  have out {i} (hi : i∈S) : i∉R := fun r => op i hi i r (by simp)
  have all := capacity c (insert v R) (u:=u) (by simp [ne,out hu])
  rw [sum_insert (out hv),(load c ha (op u hu)).1] at all
  have hit : long a (f u) (f v) = 2^a := by
    unfold long Shear.hits
    have meet (t : Fin (2^a)) : (f v).1-(f u).1 ≡ (t.val:ℤ)*((f v).2-(f u).2) [ZMOD (2^a:ℕ)] := by
      rw [Int.modEq_iff_dvd,Nat.cast_pow,Nat.cast_ofNat]
      exact dvd_sub (dvd_mul_of_dvd_right (y u hu v hv) _) (x u hu v hv)
    simp only [meet,↓reduceIte]
    simp
  omega

#print axioms advance
#print axioms terminal
end Torus.BinaryBudget
