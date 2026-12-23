import TorusFivePrimeDigit
import TorusFivePrimeBudget

/-! A hereditary strict inequality on the long directions. -/
namespace Torus.PrimeBudget
open Finset
variable {p a k j z h : ℕ} {S T : Finset (Fin k)} {f : Fin k → Point}

def reserve (p a j z : ℕ) (f : Fin k → Point) (S : Finset (Fin k)) :=
  ∀ u ∈ S, (∑ i ∈ S.erase u, long p a (f u) (f i)) + p^j*z < p^j*S.card

noncomputable def both (p a h : ℕ) (A B : Point) := long p a A B + costAt p a h A B

theorem leaf {u : Fin k} (hu : u∈S)
    (x : share p (fun i => (f i).1) a S) (y : share p (fun i => (f i).2) a S) :
    p^a*(S.card-1) ≤ ∑ v ∈ S.erase u, both p a h (f u) (f v) := by
  rw [←card_erase_of_mem hu,mul_comm,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro v hv
  have vs := (mem_erase.mp hv).2
  suffices long p a (f u) (f v) = p^a by unfold both; omega
  unfold long Shear.hits
  have meet (t : Fin (p^a)) : (f v).1-(f u).1 ≡ (t.val:ℤ)*((f v).2-(f u).2) [ZMOD (p^a:ℕ)] := by
    rw [Int.modEq_iff_dvd,Nat.cast_pow]
    exact dvd_sub (dvd_mul_of_dvd_right (y u hu v vs) _) (x u hu v vs)
  simp only [meet,↓reduceIte]
  simp

theorem split_sum (ts : T ⊆ S) {u : Fin k} (hu : u∈T) (g : Fin k → ℕ) :
    (∑ i ∈ S.erase u, g i) = (∑ i ∈ S \ T, g i) + ∑ i ∈ T.erase u, g i := by
  have eq : S.erase u \ T.erase u = S \ T := by
    ext i
    by_cases e : i=u
    · subst i;simp [hu]
    simp [e]
  rw [←sum_sdiff (erase_subset_erase u ts),eq]

theorem descend (hp : p.Prime) (hj : j<a) (sp : 0<S.card)
    (rx : reserve p a j z f S)
    (x : share p (fun i => (f i).1) j S) (y : share p (fun i => (f i).2) j S) :
    ∃ T ⊆ S, z/p < T.card ∧ reserve p a (j+1) (z/p) f T ∧
      share p (fun i => (f i).1) (j+1) T ∧ share p (fun i => (f i).2) (j+1) T ∧
      ∀ u∈T, ∀ v∈S, v∉T → p^j ≤ both p a h (f u) (f v) := by
  have pp := hp.pos
  obtain ⟨A,asub,amay,ay,ay'⟩ := choose pp sp y
  have ap : 0<A.card := by
    by_contra! no
    rw [show A.card=0 by omega,mul_zero] at amay
    omega
  obtain ⟨T,ta,tmax,tx,tx'⟩ := choose (g:=fun i => (f i).1) (j:=j) pp ap
    (fun i hi v hv => x i (asub hi) v (asub hv))
  have ts := Subset.trans ta asub
  have raw (u) (hu : u∈T) :
      (∑ i ∈ T.erase u, long p a (f u) (f i))+p^j*z < p^j*A.card := by
    have pay := rx u (ts hu)
    rw [split_sum asub (ta hu)] at pay
    have fixed (v) (hv : v∈S \ A) : long p a (f u) (f v)=p^j := by
      obtain ⟨vs,va⟩ := mem_sdiff.mp hv
      exact lower hp hj (x u (ts hu) v vs) (y u (ts hu) v vs) (ay' u (ta hu) v vs va)
    rw [sum_congr rfl fixed,sum_const,smul_eq_mul,card_sdiff_of_subset asub,mul_comm,
      Nat.mul_sub] at pay
    have le : (∑ i ∈ T.erase u, long p a (f u) (f i)) ≤
        ∑ i ∈ A.erase u, long p a (f u) (f i) :=
      sum_le_sum_of_subset (erase_subset_erase u ta)
    omega
  have keep : reserve p a (j+1) (z/p) f T := by
    intro u hu
    have l := Nat.mul_le_mul_left (p^j) (Nat.mul_div_le z p)
    have r := Nat.mul_le_mul_left (p^j) tmax
    rw [pow_succ,mul_assoc,mul_assoc]
    exact lt_of_le_of_lt (Nat.add_le_add_left l _) ((raw u hu).trans_le r)
  have size : z/p < T.card := by
    have tp : 0<T.card := by
      by_contra! no
      rw [show T.card=0 by omega,mul_zero] at tmax
      omega
    obtain ⟨u,hu⟩ := card_pos.mp tp
    exact Nat.lt_of_mul_lt_mul_left ((Nat.le_add_left _ _).trans_lt (keep u hu))
  refine ⟨T,ts,size,keep,tx,(fun i hi v hv => ay i (ta hi) v (ta hv)),?_⟩
  intro u hu v vs vt
  unfold both
  by_cases va : v ∈ A
  · exact (charge hp hj ⟨x u (ts hu) v vs,tx' u hu v va vt,ay u (ta hu) v va⟩).trans
      (Nat.le_add_left _ _)
  rw [lower hp hj (x u (ts hu) v vs) (y u (ts hu) v vs) (ay' u (ta hu) v vs va)]
  exact Nat.le_add_right _ _

#print axioms descend
end Torus.PrimeBudget
