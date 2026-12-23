import TorusFiveArborEnergyGain
namespace Torus.Chain.Canopy.Energy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
variable {ι : Type} {p a d b k j m n h t : ℕ} {u v : ι}
variable {f : ι → Point}
variable {S U : Finset ℕ} {x y r g c : ℕ} {z : ℕ → ℤ}
variable [Fact p.Prime] {s : ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Pencil.Arbor.Depth Torus.Chain.Divide Jump

def expense (p c : ℕ) := ∑ i ∈ range (c+1), p^i*(p+2+(c-i)*(p-1))

omit [Fact p.Prime] in
theorem expense_step (p c : ℕ) :
    expense p (c+1) = p+2+(c+1)*(p-1) + p*expense p c := by
  rw [expense, expense, sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp
  apply sum_congr rfl
  intro i _
  rw [pow_succ',Nat.succ_sub_succ_eq_sub,mul_assoc]

omit [Fact p.Prime] in
theorem expense_eq (P : 0 < p) (c : ℕ) :
    (p-1)*(expense p c + (c+1)) + (p+3) = (p+3)*p^(c+1) := by
  induction c with
  | zero =>
    simp only [expense,sum_range_one,Nat.sub_self,zero_mul,add_zero,pow_zero,one_mul,
      zero_add,pow_one]
    rw [add_assoc p 2 1,show 2+1=3 by decide,←add_one_mul,
      show p-1+1=p by omega,mul_comm]
  | succ c ih =>
    rw [expense_step,pow_succ,←mul_assoc,←ih]
    have R : p=(p-1)+1 := (Nat.sub_add_cancel P).symm
    generalize p-1 = r at *
    generalize expense p c = s
    rw [R]
    ring

theorem available (O : 2<p) (H : Feasible p (d+(a+1)) (2*(d+(a+1))+c) z)
    (R : r < p^d) (V : DeepAt p d (d+(a+1)) d z r) :
    ∃ j ≤ c, starts p d (a+1) (d+j) z r := by
  rw [show d+(a+1)=a+d+1 by omega] at H
  obtain ⟨g,G,D,N,_⟩ := extremal O H R
  rw [show a+d+1=d+(a+1) by omega] at D N
  have B : starts p d (a+1) g z r := ⟨D,N⟩
  have X := B.lower V
  exact ⟨g-d,by omega,by rwa [Nat.add_sub_of_le X]⟩

/-- Proportion of input classes at depth d gaining at least d digits.
    Only the outputs of the representatives have to agree through t digits. -/
theorem proportion (O : 2<p) (H : Feasible p (d+(a+1)) (2*(d+(a+1))+c) z)
    (R : U ⊆ range (p^d)) (B : ∀ r ∈ U, DeepAt p d (d+(a+1)) d z r)
    (T : Together p t z U) (M : t ≤ d) :
    (p+d*(p-1))*U.card ≤ expense p c * (p^(d-t)*p^d) := by
  let W := fun j : ℕ => U.filter (starts p d (a+1) (d+j) z)
  have L (j : ℕ) : W j ⊆ U := filter_subset _ _
  have K : U ⊆ (range (c+1)).biUnion W := by
    intro r A
    obtain ⟨j,J,V⟩ := available O H (mem_range.mp (R A)) (B r A)
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨A,V⟩⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card K).trans card_biUnion_le)).trans
  rw [mul_sum,expense,sum_mul]
  apply sum_le_sum
  intro j J
  exact one_gain O H ((L _).trans R) (fun _ A => (mem_filter.mp A).2)
    (fun _ X _ Y => T _ (L j X) _ (L j Y)) M (Nat.lt_succ_iff.mp (mem_range.mp J))

#print axioms proportion
#print axioms expense_eq
end Torus.Chain.Canopy.Energy
