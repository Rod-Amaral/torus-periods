import TorusFiveArborSwitchCount
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {F:Finset (Event ι 2)} {u₁ v₁:ZMod 2} {x₁:ι→ZMod 2}

variable [Fintype ι]

theorem doubling (co:(r*s).Coprime 2):
    Lifts r s 2 a b g ↔ Valid (lines r s 2 a b g):=
  (lifts_iff co).trans (criterion (Flow.listLines _ _ _ _ _ _))

theorem alternatives (co:(r*s).Coprime 2) (H:Lifts r s 2 a b g):
    (univ.filter (Avoids (lines r s 2 a b g))).card=
      2^Fintype.card (Components (lines r s 2 a b g)):=
  total (Flow.listLines _ _ _ _ _ _) ((doubling co).mp H)

theorem binary (hr:0<r) (co:r.Coprime 2) (ha:0<a):
    (exactFormula (r*2^a)).factorization 2≤b+1 ↔
      ∀s∈(Torus.period r).divisors,
      ∃g:Fin (2^a*tau r s)→Point,Valid (lines r s 2 a b g):=by
  rw [Repair.period_iff hr co ha]
  exact forall_congr' fun s=>forall_congr' fun _=>exists_congr fun g=>
    criterion (Flow.listLines _ _ _ _ _ _)

theorem binaryRepair (co:(r*s).Coprime 2) (ha:0<a) (R:Room 2 a d g):
    Packing.Recode r s 2 a (a+d) (d+1) g ↔ Valid (hazards r s 2 a d g):=
  (recode co).trans (criterion (Flow.listHazards ha R))

theorem allTails (hr:0<r) (co:r.Coprime 2) (ha:0<a)
    (J:∀s∈(Torus.period r).divisors,∃g:Fin (2^a*tau r s)→Point,
      Room 2 a d g ∧ Valid (hazards r s 2 a d g)):
    2*r≤2^(d+1) ∧ (exactFormula (r*2^a)).factorization 2≤a+(d+1) ∧
    ∀k,0<k → (exactFormula (r*2^(a+k))).factorization 2≤a+(d+1)+heightIndex 2 k:=by
  have B:Bases r 2 a (d+1):=by
    intro s S
    obtain ⟨g,R,V⟩:=J s S
    obtain ⟨_,_,G,K⟩:=(binaryRepair (divisor_coprime (prime 2) co S) ha R).mpr V
    exact ⟨_,G,K⟩
  exact ⟨B.size hr,B.period hr co ha⟩

#print axioms doubling
#print axioms alternatives
#print axioms binary
#print axioms binaryRepair
#print axioms allTails

end Switch

end Repair

end Torus.Compression
