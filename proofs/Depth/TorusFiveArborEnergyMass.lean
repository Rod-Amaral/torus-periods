import TorusFiveArborEnergyScore
namespace Torus.Chain.Canopy.Energy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
variable {ι : Type} {p a d b k j m n h t : ℕ} {u v : ι} {S : Finset ι}
variable {f : ι → Point}

noncomputable def pairs (p j : ℕ) (f : ι → Point) (S : Finset ι) :=
  ∑ u ∈ S, ∑ v ∈ S, hit p j (f u) (f v)

def labels (p j k : ℕ) (f : ι → Point) (S : Finset ι) :=
  ∃ (L : ι → Fin k), ∀ u ∈ S, ∀ v ∈ S, L v = L u → same p j (f u) (f v)

theorem labels.count (L : labels p j k f S) : S.card^2 ≤ k * pairs p j f S := by
  obtain ⟨g,G⟩ := L
  let z := fun i : Fin k => #(S.filter (fun v => g v = i))
  have A : ∑ i, z i = S.card := by
    simpa [z] using sum_fiberwise S g (fun _ => (1:ℕ))
  have B : S.card^2 ≤ k * ∑ i, (z i)^2 := by
    rw [←A]
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => 1) z
  refine B.trans (Nat.mul_le_mul_left _ ?_)
  rw [pairs, ←sum_fiberwise S g]
  apply sum_le_sum
  intro i _
  rw [sq,show z i * z i = ∑ _u ∈ S with g _u = i, z i by simp [z]]
  apply sum_le_sum
  intro x X
  have E := mem_filter.mp X
  change #(S.filter fun v => g v = i) ≤ _
  rw [card_filter]
  apply sum_le_sum
  intro y Y
  split
  · rename_i T
    rw [hit,ite_eq_left (G x E.1 y Y (T.trans E.2.symm))]
  · exact Nat.zero_le _

noncomputable def mass (p a : ℕ) (f : ι → Point) (S : Finset ι) :=
  ∑ u ∈ S, ∑ v ∈ S, score p a (f u) (f v)

theorem mass_eq :
    mass p a f S = S.card^2 + ∑ j ∈ range a, (p-1)*p^j*pairs p (j+1) f S := by
  simp only [mass,score,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sq,pairs,mul_sum]
  congr 1
  rw [sum_comm (s:=range a)]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]

theorem mass_le (P : p.Prime) (M : 0<a) (C : Cap (p^a) (p^(a+h)) f)
    (X : ∀ i j, i ≠ j → ¬ (p:ℤ)^a ∣ (f j).1-(f i).1) :
    mass p a f S ≤ S.card * bound p a h := by
  rw [←smul_eq_mul,←sum_const]
  exact sum_le_sum (fun _ U => upper P M C X U)

def early (p d : ℕ) (f : ι → Point) (S : Finset ι) :=
  ∀ j < d, labels p (j+1) (p^(j+1)) f S

def late (p d k b : ℕ) (f : ι → Point) (S : Finset ι) :=
  ∀ i < k, labels p (d+i+1) (b*p^(i+1)) f S

theorem early.pay (E : early p d f S) :
    d * ((p-1)*S.card^2) ≤ p * ∑ j ∈ range d, (p-1)*p^j*pairs p (j+1) f S := by
  rw [←card_range d, ←smul_eq_mul, ←sum_const,card_range,mul_sum]
  apply sum_le_sum
  intro j J
  have B := Nat.mul_le_mul_left (p-1) (E j (mem_range.mp J)).count
  exact B.trans (le_of_eq (by ring))

theorem late.pay (E : late p d k b f S) (B : S.card = b * p^k) (U : 0 < S.card) :
    k * ((p-1)*p^(d+k)*S.card) ≤
      p * ∑ i ∈ range k, (p-1)*p^(d+i)*pairs p (d+i+1) f S := by
  conv_lhs => lhs;rw [←card_range k]
  rw [←smul_eq_mul, ←sum_const,mul_sum]
  apply sum_le_sum
  intro i I
  have L := (E i (mem_range.mp I)).count
  have T : 0 < b := Nat.pos_of_mul_pos_right (B ▸ U : 0 < b * p^k)
  apply Nat.le_of_mul_le_mul_left _ T
  have R := Nat.mul_le_mul_left ((p-1)*p^d) L
  rw [B] at R ⊢
  exact le_trans (le_of_eq (by ring)) (R.trans (le_of_eq (by ring)))

end Torus.Chain.Canopy.Energy
