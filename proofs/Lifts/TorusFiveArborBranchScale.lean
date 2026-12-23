import TorusFiveArborBranchDirect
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

namespace Branch
variable {h a₁ b₁ u₁ t₁:ℕ}

omit [Fact p.Prime] in
theorem scale (B:1≤t) (U:4*t^2+4≤k+1):
    2*cost (k+1) t≤k^4:=by
  have E:4*t^2≤k+1:=by omega
  have D:9+4*t≤4*(k+1):=by nlinarith
  have L:=Nat.mul_le_mul E D
  have J:=Nat.mul_le_mul_right ((k+1)^3) U
  have Z:2*(k+1)^2+4≤6*k^2+8*k+3:=by nlinarith
  unfold cost
  nlinarith only [L,J,Z,show 0≤k by omega]

def high (p t:ℕ):Prop:=8<p ∧ ∃k:ℕ,2≤k ∧ p≤k^4 ∧ 2*cost k t≤p

omit [Fact p.Prime] in
theorem high_of (B:0<t) (H:(4*t^2+4)^4≤p):high p t:=by
  have X:8<p:=by
    have V:2^4≤p:=(Nat.pow_le_pow_left (by omega:2≤4*t^2+4) 4).trans H
    omega
  have E:∃k:ℕ,p≤k^4:=⟨p,by nlinarith [Nat.pow_le_pow_right (by omega:0<p) (by decide:1≤4)]⟩
  let k:=Nat.find E
  have A:p≤k^4:=Nat.find_spec E
  have K:4*t^2+4≤k:=le_of_pow_le_pow_left₀ (by decide: (4:ℕ)≠0) (by omega) (H.trans A)
  obtain ⟨j,J⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  have Z:j^4<p:=lt_of_not_ge (Nat.find_min E (show j<k by omega))
  rw [J] at K A
  exact ⟨X,j+1,by omega,A,(scale B K).trans Z.le⟩


theorem slots_pos (V:0<c) (M:0<m) (n:ℕ):0<slots c m n:=by
  unfold slots
  exact Nat.mul_pos M (prod_pos fun _ _=>Nat.mul_pos (Nat.succ_pos _) V)

theorem direct_all (H:Arc (Parabola.graph f)) (K:Arc (Parabola.graph g))
    (M:0<m) (N:0<n) (P:(4*(slots (budget m) m n)^2+4)^4≤p)
    (C:Common m U univ) (B:Safe m n f g U R univ univ):f=g:=by
  obtain ⟨G,k,X,Y,J⟩:=high_of (slots_pos (show 0<budget m from Nat.succ_pos _) M n) P
  exact direct H K M N G X Y C B J

#print axioms direct_all

end Branch

end
end Torus.Mirror.Spin.Mixing
