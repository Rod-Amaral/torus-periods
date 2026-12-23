import TorusFiveChainGridHigh
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

def label (q:ℕ) := ((q/64+15)*(q%16+15)^3%16)/2
def corresponding (u:ℕ):=16+((2*u+1)^3%16)/2

set_option maxHeartbeats 15000000 in
theorem test_labels : ∀x:Fin 16,∀y:Fin 64,∀u:Fin 8,
    ((slopeCode u).testBit (ix x y)=true ↔ x.val%2=0 ∧ y.val%4=0 ∧ label (ix x y)=u) ∧
    ((slopeCode u).testBit (ix x y)=true →
      (tile (straight (corresponding u))).testBit (gap 65 (ix x y))=true):=by decide +kernel

variable (B:Board) {i j k:I23} {u:ℕ}

theorem Board.code (i:I23) (h:u<8) :
    ((slopeCode u).testBit (B.key i)=true ↔ i∈B.part 0 0 ∧ label (B.key i)=u) ∧
    ((slopeCode u).testBit (B.key i)=true →
      (tile (straight (corresponding u))).testBit (gap 65 (B.key i))=true):=by
  obtain ⟨x,y,hx,hy,e,hx',hy'⟩:=coords (B.pt i)
  have E:=test_labels ⟨x,hx⟩ ⟨y,hy⟩ ⟨u,h⟩
  dsimp only at E
  unfold key
  rw [e,B.part_mem,E.1]
  refine ⟨?_,fun h=>E.2 (E.1.mpr h)⟩
  change B.x i%16=x at hx'
  change B.y i%64=y at hy'
  omega

theorem Board.distinct (b:B.At j 1 2) (hi:i∈B.part 0 0) (hk:k∈B.part 0 0)
    (e:label (B.key i)=label (B.key k)) : i=k:=by
  have n:label (B.key k)<8:=by unfold label;omega
  have x:=B.code i n
  have y:=B.code k n
  have ix:=x.2 (x.1.mpr ⟨hi,e⟩)
  have kx:=y.2 (y.1.mpr ⟨hk,rfl⟩)
  have ne:∀l∈B.part 0 0,l≠j:=by
    intro l hl
    rintro rfl
    have s:=b.1
    unfold Int.ModEq at s
    rw [B.part_mem] at hl
    omega
  refine B.on_ray (corresponding (label (B.key k))) (by unfold corresponding;omega)
    (ne i hi) (ne k hk).symm ?_ ?_ <;> rw [b.key]
  · exact ix
  exact kx

theorem Board.whole (i:I23) : entire.testBit (B.key i)=true ↔ i∈B.zone 0 1:=by
  rw [entire,Nat.testBit_or,Bool.or_eq_true,B.records.2.2.1 i,B.records.2.2.2 i,
    B.part_mem,B.part_mem,B.zone_mem]
  omega

#print axioms Board.distinct
end

end Torus.Chain
