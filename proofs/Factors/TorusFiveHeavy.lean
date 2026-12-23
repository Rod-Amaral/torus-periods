import TorusFivePrimeReserve

/-! Follow a heavy branch through *both* coordinate digits. -/
namespace Torus.PrimeBudget
open Finset
variable {p a k j h m : ℕ} {S T : Finset (Fin k)} {f : Fin k → Point}

def extra (p : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,m => (p-1)*(m/p^2)+p*extra p n (m/p^2)

theorem heavy (hp : p.Prime) (hj : j<a) (sp : m<S.card)
    (x : share p (fun i => (f i).1) j S) (y : share p (fun i => (f i).2) j S) :
    ∃ T ⊆ S, m/p^2 < T.card ∧
      share p (fun i => (f i).1) (j+1) T ∧ share p (fun i => (f i).2) (j+1) T ∧
      ∀ u∈T, ∀ v∈S, v∉T → p^j ≤ both p a h (f u) (f v) := by
  have sp0 : 0<S.card := by omega
  have pp := hp.pos
  obtain ⟨A,asub,amay,ay,ay'⟩ := choose pp sp0 y
  have ap : 0<A.card := by
    by_contra! no
    rw [show A.card=0 by omega,mul_zero] at amay
    omega
  obtain ⟨T,ta,tmax,tx,tx'⟩ := choose (g:=fun i => (f i).1) (j:=j) pp ap
    (fun i hi v hv => x i (asub hi) v (asub hv))
  have ts := Subset.trans ta asub
  have size : m/p^2 < T.card := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<p^2)).mpr
    rw [mul_comm,pow_two,mul_assoc]
    exact sp.trans_le (amay.trans (Nat.mul_le_mul_left p tmax))
  refine ⟨T,ts,size,tx,(fun i hi v hv => ay i (ta hi) v (ta hv)),?_⟩
  intro u hu v vs vt
  unfold both
  by_cases va : v ∈ A
  · exact (charge hp hj ⟨x u (ts hu) v vs,tx' u hu v va vt,ay u (ta hu) v va⟩).trans
      (Nat.le_add_left _ _)
  rw [lower hp hj (x u (ts hu) v vs) (y u (ts hu) v vs) (ay' u (ta hu) v vs va)]
  exact Nat.le_add_right _ _


#print axioms heavy
end Torus.PrimeBudget
