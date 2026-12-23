import TorusFiveArborSurplusReduce
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime]
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι}
variable {c:ι→ℕ}  {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Surplus
variable {x y u v w:ι→ZMod p} {t₀ u₀:ZMod p} {S T U E:Event ι p} {F G B C:Finset (Event ι p)}

def Certified (F:Finset (Event ι p)):Prop:=
  ∃G,Reduce F G ∧ Cheap G ∧ ¬Blocked G

theorem Certified.avoid (P:2<p) (V:∀T∈F,Affine T) (H:Flow.Listed F) (D:Certified F):
    ∃x,Avoids F x:=by
  obtain ⟨G,A,L,K⟩:=D
  exact (A.geometric P V H L).mpr K

variable [Fintype ι]

theorem lift_test (P:2<p) (co:(r*s).Coprime p)
    (Q:Reduce (lines r s p a b g) G) (L:Cheap G):Lifts r s p a b g ↔ ¬Blocked G:=
  (lifts_iff co).trans (Q.geometric P (fun _ T=>affineLines T) (Flow.listLines r s p a b g) L)

theorem repair_test (P:2<p) (co:(r*s).Coprime p) (ha:0<a) (R:Room p a d g)
    (Q:Reduce (hazards r s p a d g) G) (L:Cheap G):
    Packing.Recode r s p a (a+d) (d+1) g ↔ ¬Blocked G:=
  (recode co).trans (Q.geometric P (fun _ T=>affineHazards T) (Flow.listHazards ha R) L)

theorem period (P:2<p) (hr:0<r) (co:r.Coprime p) (ha:0<a)
    (H:∀s∈(Torus.period r).divisors,
      ∃g:Fin (p^a*tau r s)→Point,Certified (lines r s p a b g)):
    (exactFormula (r*p^a)).factorization p≤b+1:=by
  apply (period_iff hr co ha).mpr
  intro s S
  obtain ⟨g,D⟩:=H _ S
  exact ⟨g,D.avoid P (fun _ T=>affineLines T) (Flow.listLines r s p a b g)⟩

open Torus.Compression.Pivot.Majority.Samples
open Torus.Compression.Repair.Column

set_option maxRecDepth 8192

theorem at729 (H:Feasible 3 6 14 z) (Q:∀i<243,Pair 5 5 z i)
    (A:Apart 3 5 6 (vote 5 5 z)) (P:Certified (system 5 5 z)):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨_,K⟩:=P.avoid (by decide) (fun _ T=>affineHazards T) (Flow.ten H Q A)
  obtain ⟨v,V,_,M⟩:=(block_iff (a:=5) (d:=6)).mp (Column.block H.lip K)
  exact shorter729 V M

end Surplus

end Repair

end Torus.Compression
