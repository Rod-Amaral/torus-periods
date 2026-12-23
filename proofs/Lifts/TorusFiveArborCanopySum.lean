import TorusFiveArborCanopyPay
import TorusFiveArborOffsetUnits
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Sums (units_le)

def rounds (p j b:ℕ):=p^j*Torus.Compression.Sums.units p j b

theorem rounds_ge (p j b:ℕ) [Fact p.Prime] : b≤rounds p j b := units_le.mp le_rfl

theorem rounds_le (B:b≤p^j*k) : rounds p j b≤p^j*k:=Nat.mul_le_mul_left _ (units_le.mpr B)

theorem rounds_high (B:p^j<b) : 2*p^j≤rounds p j b:=by
  rw [rounds,mul_comm 2]
  apply Nat.mul_le_mul_left
  by_contra! R
  have K:=units_le.mp (show Torus.Compression.Sums.units p j b ≤1 by omega)
  omega

theorem budget (H:Feasible p (a+1) n z) (L:S⊆range (p^(a+1)))
    (Q:Safe p (a+1) d z S) (K:Together p d z S) :
    ∑ j∈range (a+1),rounds p j S.card ≤ (p-1+(a+1))*p^a := by
  by_cases N:S.Nonempty
  · obtain ⟨x,X,C⟩:=path K N a
    have B (j) (J:j∈range (a+1)) :
        rounds p j S.card≤due p (a+1) j d z x + p^a :=
      (rounds_le (C j (Nat.le_of_lt_succ (mem_range.mp J)))).trans
        (step Q X L (Nat.le_of_lt_succ (mem_range.mp J)))
    have V:=sum_le_sum B
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at V
    rw [add_mul]
    exact V.trans (Nat.add_le_add_right (upper H (mem_range.mp (L X)) d) _)
  rw [not_nonempty_iff_eq_empty.mp N,card_empty]
  simp [rounds,Torus.Compression.Sums.units_zero]

theorem mass (H:Feasible p (a+1) n z) (L:S⊆range (p^(a+1)))
    (Q:Safe p (a+1) d z S) (K:Together p d z S) :
    (a+1)*S.card ≤ (p-1+(a+1))*p^a := by
  apply le_trans _ (budget H L Q K)
  simpa only [sum_const,card_range,smul_eq_mul] using
    sum_le_sum (s:=range (a+1)) (fun j _=>rounds_ge p j S.card)

theorem massStrong (H:Feasible p (a+1) n z) (L:S⊆range (p^(a+1)))
    (Q:Safe p (a+1) d z S) (K:Together p d z S) :
    a*S.card ≤ (p-2+a)*p^a := by
  by_cases Y:S.card≤p^a
  · exact Nat.mul_le_mul (by omega) Y
  have Z:=rounds_high (lt_of_not_ge Y)
  have V:=sum_le_sum (s:=range a) (fun j _=>rounds_ge p j S.card)
  rw [sum_const,card_range,smul_eq_mul] at V
  have B:=budget H L Q K
  have P:=(prime p).two_le
  rw [sum_range_succ,show p-1+(a+1)=p-2+a+2 by omega,add_mul] at B
  omega

end Torus.Chain.Canopy
