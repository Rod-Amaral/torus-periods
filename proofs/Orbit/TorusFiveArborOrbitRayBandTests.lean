import TorusFiveArborOrbitRayBandUnit
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}

open Digits Ovals Extension
variable {S T s u v e w:ℕ}


/-- A fixed arithmetic family of cutoffs, independent of any smaller cap number. -/
theorem tests (hm:1<m) (ht:0<T):
    SetPeriod m T ↔ ∀q∈m.primeFactors,
      Period m (2*ordProj[q] m) T ∧
      ∀u:ℕ,q<u → u≤2*ordCompl[q] m → Period m (ordProj[q] m*u) T:=by
  constructor
  · intro H q _
    have P:=(setPeriod_iff hm).mp H
    exact ⟨of_period P _,fun _ _ _=>of_period P _⟩
  intro F
  apply from_parts hm ht
  intro q hq
  obtain ⟨D,G⟩:=F q hq
  exact part_pass (k:=0) hm hq (primary_floor hq D) (by simpa only [zero_add,pow_one] using G)

theorem clip_amplification (hm:1<m) (H:q∈m.primeFactors)
    (D:component m q+k≤T.factorization q)
    (small:h<ordProj[q] m*(q^(k+1)+1)) (C:Clip m h T):
    (exactFormula m).factorization q≤T.factorization q:=
  part_pass hm H D (fun _ A _=>C.observe
    (small.trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt A))))

/-- Coverage above the cutoff and a known lower bound together certify a period. -/
theorem clip_certificate (hm:1<m) (f:ℕ→ℕ)
    (small:∀q∈m.primeFactors,h<ordProj[q] m*(q^(f q+1)+1))
    (base:∀q∈m.primeFactors,component m q+f q≤T.factorization q):
    Clip m h T ↔ SetPeriod m T:=by
  refine ⟨fun C=>from_parts hm C.1 (fun q H=>?_),fun Y=>Clip.of_full hm Y h⟩
  exact clip_amplification hm H (base q H) (small q H) C

theorem clip_min (hm:1<m) (small:∀q∈m.primeFactors,h<2*ordProj[q] m):
    Clip m h T ↔ SetPeriod m T:=by
  refine ⟨fun H=>(tests hm H.1).mpr ?_,fun Y=>Clip.of_full hm Y h⟩
  intro q W
  refine ⟨H.observe (small q W),fun u A B=>H.observe ?_⟩
  apply (small q W).trans_le
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ ((Nat.mem_primeFactors.mp W).1.two_le.trans A.le)

end Torus.Cutoff
