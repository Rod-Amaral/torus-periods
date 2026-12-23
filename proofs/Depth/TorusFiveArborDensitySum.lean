import TorusFiveArborLindenConclusion
namespace Torus.Pencil.Arbor.Depth.Density
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem single (g:(ZMod p)→ℕ) (U:∀i,g i≤u) (i:F):
    ∑j:F,g j≤(p-1)*u+g i:=by
  rw [←sum_erase_add _ _ (mem_univ i)]
  apply Nat.add_le_add_right
  have K:=sum_le_sum (s:=univ.erase i) (f:=g) (g:=fun _=>u) (fun j _=>U j)
  simpa only [sum_const,card_erase_of_mem (mem_univ i),card_univ,ZMod.card,smul_eq_mul] using K

theorem double (g:(ZMod p)→ℕ) (U:∀i,g i≤u) (N:i≠l):
    ∑j:F,g j≤(p-2)*u+g i+g l:=by
  have D:=mem_erase.mpr ⟨N,mem_univ i⟩
  rw [←sum_erase_add _ _ (mem_univ l),←sum_erase_add _ _ D]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  have K:=sum_le_sum (s:=(univ.erase l).erase i) (f:=g) (g:=fun _=>u) (fun j _=>U j)
  simpa only [sum_const,card_erase_of_mem D,card_erase_of_mem (mem_univ l),card_univ,ZMod.card,
    smul_eq_mul,Nat.sub_sub] using K

end Torus.Pencil.Arbor.Depth.Density
