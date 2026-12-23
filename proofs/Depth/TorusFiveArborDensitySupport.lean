import TorusFiveArborDensityUpper
namespace Torus.Pencil.Arbor.Depth.Density
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

omit [Fact p.Prime] in
theorem strict (O:2<p) (V:(p+1)*x≤2*p^a):(p+1)*x<2*p^a:=by
  by_contra! L
  have K:p+1 ∣ 2*p^a:=⟨x,le_antisymm L V⟩
  have Z:Nat.Coprime (p+1) (p^a):=(show Nat.Coprime (p+1) p by rw [Nat.coprime_self_add_left];simp).pow_right a
  have M:=Nat.le_of_dvd (by decide:0<2) (Z.dvd_of_dvd_mul_right K)
  omega

theorem support (O:2<p) (f:ℕ→F)
    (Q:∀A:F,(p+1)*groupSize p m f A ≤ 2*p^m):
    p+1<2*#((range (p^m)).image f):=by
  let S:Finset F:=(range (p^m)).image f
  have E:∑A∈S,groupSize p m f A=p^m:=by
    unfold groupSize
    rw [sum_card_fiberwise_eq_card_filter _ _ f,filter_true_of_mem]
    · exact card_range _
    exact fun i I=>mem_image_of_mem f I
  have P:S.Nonempty:=⟨f 0,mem_image_of_mem _ (mem_range.mpr (Nat.pow_pos (prime p).pos))⟩
  have L:=sum_lt_sum_of_nonempty (s:=S) (f:=fun A=>(p+1)*groupSize p m f A)
    (g:=fun _=>2*p^m) P (fun A _=>strict O (Q A))
  rw [←mul_sum,E,sum_const,smul_eq_mul,←mul_assoc,mul_comm (#S) 2] at L
  exact Nat.lt_of_mul_lt_mul_right L

end Torus.Pencil.Arbor.Depth.Density
