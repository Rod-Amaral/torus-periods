import TorusFiveArborBranchAlternate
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

variable {r:ℕ}

def pay (r:ℕ):ℕ:=max 1 (4*r.primeFactors.card)
def fee (r s:ℕ):ℕ:=slots (pay r) r s
def charge (t:ℕ):ℕ:=(36*t^2+4)^4

theorem positive (r:ℕ):0<pay r:=by unfold pay;omega
theorem fee_pos (H:0<r) (s:ℕ):0<fee r s:=slots_pos (positive r) H s

omit [Fact p.Prime] in
theorem enough_fee (B:0<t) (P:charge t≤p) (r:ℕ):
    Enough p t (r.primeFactors.card*((p-1)/pay r)+0):=by
  have E:(4*(3*t)^2+4)^4≤p:=by rw [show 4*(3*t)^2=36*t^2 by ring];exact P
  obtain ⟨H,k,X,Y,J⟩:=high_of (by omega:0<3*t) E
  have D:2*cost k (2*t)≤cost k (3*t):=by
    unfold cost
    nlinarith only [show 1≤t^2 by nlinarith,show 0≤k^3*t^2 by positivity,
      show 0≤t^3 by positivity]
  have C:4*(r.primeFactors.card*((p-1)/pay r))≤p-1:=by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ (le_max_right _ _)).trans (Nat.mul_div_le _ _)
  exact ⟨H,k,X,Y,by omega⟩

theorem clean (C:(m*q^b).Coprime (r*s))
    (H:Arc (Parabola.graph f)) (K:Arc (Parabola.graph g))
    (Q:q.Prime) (M:0<m) (G:q∣m) (Z:0<r) (V:0<s)
    (A:Common (m*r) U univ) (B:Common (m*r) R univ)
    (P:charge (m*fee r s)≤p)
    (L:Safe (m*r) (q^b*s) f g U R univ univ)
    (E:Safe (m*r) (q^b*s) g f R U univ univ):f=g:=
  (rules (positive r) Z V).alternate C H K Q M G A B
    (enough_fee (Nat.mul_pos M (fee_pos Z s)) P r)
    (by simp [ZMod.card]) (by simp [ZMod.card]) L E

#print axioms clean

end Branch

end
end Torus.Mirror.Spin.Mixing
