import TorusFloor

/-! A sequence of majority choices for binary coordinates. -/
namespace Torus.BinaryBudget
open Finset
variable {k j n m : ℕ}

def share (g : Fin k → ℤ) (j : ℕ) (S : Finset (Fin k)) :=
  ∀ i ∈ S, ∀ v ∈ S, (2:ℤ)^j ∣ g v-g i

theorem same {g : Fin k → ℤ} {S : Finset (Fin k)} (sg : share g j S)
    {i v w : Fin k} (hi : i∈S) (hv : v∈S) (hw : w∈S)
    (ne : ¬ (2:ℤ)^(j+1) ∣ g v-g i) (nf : ¬ (2:ℤ)^(j+1) ∣ g w-g i) :
    (2:ℤ)^(j+1) ∣ g w-g v := by
  obtain ⟨x,hx⟩ := sg i hi v hv
  obtain ⟨y,hy⟩ := sg i hi w hw
  rw [pow_succ,hx,Int.mul_dvd_mul_iff_left (by positivity)] at ne
  rw [pow_succ,hy,Int.mul_dvd_mul_iff_left (by positivity)] at nf
  rw [show g w-g v = 2^j*(y-x) by rw [mul_sub,←hx,←hy];ring,
    pow_succ,Int.mul_dvd_mul_iff_left (by positivity)]
  omega

theorem half {g : Fin k → ℤ} {S : Finset (Fin k)} (pos : 0<S.card) (sg : share g j S) :
    ∃ T ⊆ S, S.card ≤ 2*T.card ∧ share g (j+1) T ∧
      ∀ i ∈ T, ∀ v ∈ S, v ∉ T → ¬ (2:ℤ)^(j+1) ∣ g v-g i := by
  obtain ⟨u,hu⟩ := card_pos.mp pos
  let A := S.filter fun i => (2:ℤ)^(j+1) ∣ g i-g u
  let B := S.filter fun i => ¬(2:ℤ)^(j+1) ∣ g i-g u
  have e : A.card+B.card=S.card := card_filter_add_card_filter_not _
  by_cases h : B.card ≤ A.card
  · refine ⟨A,filter_subset _ _,by omega,?_,?_⟩
    · intro i hi v hv
      simpa using dvd_sub (mem_filter.mp hv).2 (mem_filter.mp hi).2
    intro i hi v hv no he
    exact no (mem_filter.mpr ⟨hv,by simpa using dvd_add he (mem_filter.mp hi).2⟩)
  refine ⟨B,filter_subset _ _,by omega,?_,?_⟩
  · intro i hi v hv
    exact same sg hu (mem_filter.mp hi).1 (mem_filter.mp hv).1
      (mem_filter.mp hi).2 (mem_filter.mp hv).2
  intro i hi v hv no he
  exact no (mem_filter.mpr ⟨hv,fun d => (mem_filter.mp hi).2 (by
    convert dvd_sub d he using 1;ring)⟩)

def price : ℕ → ℕ → ℕ
  | 0,n => n-1
  | a+1,n => n/2+2*price a ((n+1)/2)

theorem monotone (a : ℕ) (pos : 0<n) (le : n≤m) :
    price a n + (m-n) ≤ price a m := by
  induction a generalizing n m with
  | zero => simp only [price];omega
  | succ a ih =>
    have h := ih (n:=(n+1)/2) (m:=(m+1)/2) (by omega) (by omega)
    rw [price,price]
    omega

theorem step (a : ℕ) (pos : 0<n) (hi : n≤2*m) (le : m≤n) :
    price (a+1) n ≤ n-m+2*price a m := by
  have h := monotone (n:=(n+1)/2) (m:=m) a (by omega) (by omega)
  rw [price]
  omega

#print axioms half
#print axioms step
end Torus.BinaryBudget
