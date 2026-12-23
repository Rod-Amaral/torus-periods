import TorusFiveArborAntiLaw
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ZMod p} {q j:ℕ} {U R:ZMod p→Point}

open Torus.TwoRows
variable {c s l:ℕ}

omit [Fact p.Prime] in
theorem compare (B:1≤m) (U:16*m^2+4≤k+1):
    2*cost (k+1) (2*m)≤k^4:=by
  have E:16*m^2≤k+1:=by omega
  have D:9+8*m≤2*(k+1):=by nlinarith
  have L:=Nat.mul_le_mul E D
  have J:=Nat.mul_le_mul_right ((k+1)^3) U
  have Z:2*(k+1)^2+4≤6*k^2+8*k+3:=by nlinarith
  unfold cost
  nlinarith only [L,J,Z,show 0≤k by omega]

omit [Fact p.Prime] in
theorem explicit (B:0<m) (H:(16*m^2+4)^4≤p):Big m p:=by
  have X:8<p:=by
    have V:2^4≤p:=(Nat.pow_le_pow_left (by omega:2≤16*m^2+4) 4).trans H
    omega
  have E:∃k:ℕ,p≤k^4:=⟨p,by nlinarith [Nat.pow_le_pow_right (by omega:0<p) (by decide:1≤4)]⟩
  let k:=Nat.find E
  have A:p≤k^4:=Nat.find_spec E
  have K:16*m^2+4≤k:=le_of_pow_le_pow_left₀ (by decide: (4:ℕ)≠0) (by omega) (H.trans A)
  obtain ⟨j,J⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  have Z:j^4<p:=lt_of_not_ge (Nat.find_min E (show j<k by omega))
  rw [J] at K A
  exact ⟨X,j+1,by omega,A,(compare B K).trans Z.le⟩

#print axioms explicit

end
end Torus.Mirror.Spin.Mixing
