import TorusFiveArborOrbitRayEmberLimit
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
open Digits Ovals Mix Torus.High Ridge Ridge.Palette
variable {q p a b h n:ℕ}
local notation "F" => ZMod q


theorem unbounded (C N:ℕ):
    ∃q:ℕ,q.Prime ∧ N<q ∧ ∃a b:ℕ,∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,N<p ∧ SeamData q p a b ∧
        2^(a+1)+(q-1)*(q^b-(p+1))+C*((q^b-(p+1))/(q-1))+N<q*(p+1) ∧
        IsLeast {r|SetPeriod (2*q*p) r} (p^2*(2^(a+1)*q^(b+2))) ∧
        ∀r,SetPeriod (2*q*p) r → p^2*(2^(a+1)*q^(b+2))∣r:=by
  obtain ⟨q,J,H⟩:=Nat.exists_infinite_primes (2^(20*(C+5))+N+1)
  have L:C+5≤rate q:=rate_min (by omega)
  have Y:C≤bonus q-2:=by unfold bonus;omega
  have B:2^100≤q:=le_trans (Nat.pow_le_pow_right (by decide:0<2)
    (show 100≤20*(C+5) by omega)) (by omega)
  obtain ⟨a,b,S,E,M⟩:=many H B N
  refine ⟨q,H,(Nat.le_add_left N _).trans_lt (Nat.lt_of_succ_le J),a,b,S,E,?_⟩
  intro p P
  obtain ⟨T,F₀,D,I,_⟩:=M p P
  have W:=Nat.mul_le_mul_right ((q^b-(p+1))/(q-1)) Y
  exact ⟨T,F₀,by omega,least B F₀ I⟩

end
end Torus.Duplex.Dusk
