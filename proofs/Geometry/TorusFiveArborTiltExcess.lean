import TorusFiveArborTiltEnergy
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Energy
variable [Fact p.Prime]
local notation "F" => ZMod p

variable {w g:ZMod p→ZMod p→ℕ} {l:ℕ}

/-- Two incidence counts constrain the excess l. -/
theorem deficit_energy (S:∀t c:F,scan w t c=l+g t c)
    (G:∀t:F,∑c,g t c=d) (Y:∀y:F,∃x,w y x=0):
    p*mass w≤p*((l+d)*d):=by
  have E:mass w=p*l+d:=by
    rw [←scan_sum w 0]
    simp only [S,sum_add_distrib,G,sum_const,card_univ,ZMod.card,smul_eq_mul]
  have C (y x:F):(∑t,g t (x-t*y))+(∑c,w y c)=d+p*w y x:=by
    have U:=beam w y x
    simp only [S,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,E] at U
    omega
  have J (y:F):∑c,w y c≤d:=by
    obtain ⟨x,hx⟩:=Y y
    have U:=C y x
    rw [hx,mul_zero] at U
    omega
  have L (y x:F):p*w y x≤w y x*(∑t,g t (x-t*y)):=by
    by_cases h:w y x=0
    · simp [h]
    have:=C y x
    have:=J y
    apply le_trans (b:=∑t,g t (x-t*y))
    · omega
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
  calc
    p*mass w ≤ ∑y,∑x,w y x*(∑t,g t (x-t*y)):=by
      rw [mass,mul_sum]
      apply sum_le_sum
      intro y _
      rw [mul_sum]
      exact sum_le_sum fun x _=>L y x
    _ = ∑t,∑c,scan w t c*g t c:=double_sum w g
    _ ≤ ∑_t:F,(l+d)*d:=by
      apply sum_le_sum
      intro t _
      calc
        _ ≤ ∑c,(l+d)*g t c:=by
          apply sum_le_sum
          intro c _
          have U:g t c≤d:=by
            rw [←G t]
            exact single_le_sum (f:=g t) (fun _ _=>Nat.zero_le _) (mem_univ c)
          rw [S]
          exact Nat.mul_le_mul_right _ (by omega)
        _ = _:=by rw [←mul_sum,G]
    _ = _:=by simp [ZMod.card]

theorem removeExcess (S:∀t c:F,scan w t c=l+g t c)
    (G:∀t:F,∑c,g t c=d) (Y:∀y:F,∃x,w y x=0) (small:d*d<p):l=0:=by
  have E:mass w=p*l+d:=by
    rw [←scan_sum w 0]
    simp only [S,sum_add_distrib,G,sum_const,card_univ,ZMod.card,smul_eq_mul]
  have K:=Nat.le_of_mul_le_mul_left (deficit_energy S G Y) (Fact.out (p:=p.Prime)).pos
  rw [E] at K
  by_contra h
  have lt:d<p:=by nlinarith [Nat.zero_le d]
  have R:=Nat.mul_le_mul_left (l-1) lt.le
  rw [Nat.sub_mul,Nat.sub_mul] at R
  have p1:=Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero h)
  have d1:=Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero h)
  rw [mul_comm p l,add_mul] at K
  omega

#print axioms removeExcess

end Energy

end Torus.Projection
