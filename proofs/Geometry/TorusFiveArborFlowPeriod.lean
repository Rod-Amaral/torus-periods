import TorusFiveArborFlowList
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Flow
variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

variable [Fintype ι]

theorem liftScore (co:(r*s).Coprime p):
    Lifts r s p a b g ↔ 0<score (matrix (listLines r s p a b g)):=
  (lifts_iff co).trans (cert (listLines r s p a b g)).iff

theorem periodScore (hr:0<r) (co:r.Coprime p) (ha:0<a):
    (exactFormula (r*p^a)).factorization p≤b+1 ↔
      ∀s∈(Torus.period r).divisors,
      ∃g:Fin (p^a*tau r s)→Point,0<score (matrix (listLines r s p a b g)):=by
  rw [Repair.period_iff hr co ha]
  exact forall_congr' fun s=>forall_congr' fun _=>exists_congr fun g=>(cert (listLines r s p a b g)).iff

theorem listHazards (ha:0<a) (R:Room p a d g):
    Listed (hazards r s p a d g):=by
  intro S T
  obtain ⟨N,U⟩:=mem_erase.mp T
  rcases mem_union.mp U with Q|Q
  · exact listLines r s p a (a+d) g _ Q
  obtain ⟨⟨i,j⟩,A,rfl⟩:=mem_image.mp Q
  exact .inr (pair_shape ha R (mem_filter.mp A).2 N)

theorem repairScore (co:(r*s).Coprime p) (ha:0<a) (R:Room p a d g):
    Packing.Recode r s p a (a+d) (d+1) g ↔
      0<score (matrix (listHazards (r:=r) (s:=s) ha R)):=
  (recode co).trans (cert (listHazards ha R)).iff

open Torus.Compression.Pivot.Majority.Samples
open Torus.Compression.Repair.Column

set_option maxRecDepth 8192

theorem ten (H:Feasible 3 6 14 z) (Q:∀i<243,Pair 5 5 z i)
    (A:Apart 3 5 6 (vote 5 5 z)):Listed (system 5 5 z):=
  fun _ T=>.inr (ballot_system (a:=5) (e:=5) (by decide) H Q A _ T)

theorem width729 (H:Feasible 3 6 14 z) (Q:∀i<243,Pair 5 5 z i)
    (A:Apart 3 5 6 (vote 5 5 z)) (P:0<score (matrix (ten H Q A))):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨_,K⟩:=(cert (ten H Q A)).iff.mpr P
  obtain ⟨v,V,_,M⟩:=(block_iff (a:=5) (d:=6)).mp (Column.block H.lip K)
  exact shorter729 V M

#print axioms liftScore
#print axioms periodScore
#print axioms repairScore
#print axioms width729

end Flow

end Repair

end Torus.Compression
