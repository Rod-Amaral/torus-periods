import TorusFiveArborRepairLinear
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

/-- A forbidden set of assignments. Empty and full sets are allowed. -/
abbrev Event (ι:Type) (p:ℕ):=Set (ι→ZMod p)

def Affine (S:Event ι p):Prop:=
  ∀x∈S,∀y∈S,∀z∈S,∀t:ZMod p,(fun i=>x i+t*(y i-z i))∈S

def hits (g:ι→Point) (p a b:ℕ) (i j l:ι):Event ι p:=
  {x|Line (p^a) (p^(b+1)) (add p b (g i) (x i)) (add p b (g j) (x j)) (add p b (g l) (x l))}

theorem chart (E:Far p a e (g i) (g j) (g l) W):Affine (hits g p a b i j l):=by
  intro x X y Y z Z t
  have K:=E.linear (drop X)
  apply (K _ _ _).mpr
  intro D
  have G:=(K _ _ _).mp X D
  have H:=(K _ _ _).mp Y D
  have I:=(K _ _ _).mp Z D
  linear_combination G+t*H-t*I

theorem affineHits (g:ι→Point) (i j l:ι):Affine (hits g p a b i j l):=by
  rcases farOr p a (g i) (g j) (g l) with ⟨e,W,E⟩|⟨e,W,E⟩|⟨H,I⟩
  · exact chart E
  · have K:hits g p a b i j l=hits g p a b i l j:=by
      ext x
      exact ⟨fun T=>swap T,fun T=>swap T⟩
    rw [K]
    exact chart E
  intro x _ y _ z _ t
  unfold hits
  rw [Set.mem_ofPred_eq]
  apply flat
  · exact H
  exact I

#print axioms affineHits

end Repair

end Torus.Compression
