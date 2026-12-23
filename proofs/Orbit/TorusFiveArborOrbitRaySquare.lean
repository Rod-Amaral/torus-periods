import TorusFiveArborOrbitRayProduct

namespace Torus.OrbitRay
open Finset TangentProof
open scoped Classical
noncomputable section

variable {p q m n k N c : ℕ} {I:Type} {f:I→Point} {U:Finset I} {i j l:I} {g:Point→Point→ℕ}

theorem square_prime (h:q.Prime) (ho:2<q) (h':p.Prime) (ne:q≠p):
    (q*q+(q-1))*tau (q*p) (q*p)≤q^3*(p+2):=by
  have:NeZero q:=⟨h.ne_zero⟩
  have co:=(Nat.coprime_primes h h').mpr ne
  have b:=prime_cross h' (co.mul_left co) (plane_upper _ h ho)
  rw [show q+1-2=q-1 by omega,show q+1-1=q by omega] at b
  rw [show q^3*(p+2)=q*q*(p+2)*q by ring]
  exact b

theorem three_prime (hp:p.Prime) (he:p≠3):
    11*tau (3*p) (3*p)≤27*(p+2):=square_prime (by decide) (by decide) hp he.symm

theorem three_prime_jump (hp:p.Prime) (he:5≤p):
    tau (3*p) (3*p)<3*(p+1):=by
  have h:=three_prime hp (by omega)
  omega

end
end Torus.OrbitRay
