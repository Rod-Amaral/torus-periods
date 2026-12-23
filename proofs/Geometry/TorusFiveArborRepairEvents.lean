import TorusFiveArborRepairPeel
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

variable [Fintype ι]

/-- Only triples already on lines in both factors matter. Duplicate
forbidden sets enter the family once. -/
noncomputable def lines (r s p a b:ℕ) (g:ι→Point):Finset (Event ι p):=
  ((univ:Finset (ι×ι×ι)).filter (fun (i,j,l)=>i≠j ∧ i≠l ∧ j≠l ∧
    Line r s (g i) (g j) (g l) ∧ Line (p^a) (p^b) (g i) (g j) (g l))).image
      (fun (i,j,l)=>hits g p a b i j l)

omit [Fact p.Prime] in
theorem lineSet (T:S∈lines r s p a b g):
    ∃i j l,i≠j ∧ i≠l ∧ j≠l ∧ Line r s (g i) (g j) (g l) ∧
      Line (p^a) (p^b) (g i) (g j) (g l) ∧ S=hits g p a b i j l:=by
  obtain ⟨⟨i,j,l⟩,K,rfl⟩:=mem_image.mp T
  obtain ⟨_,ij,il,jl,P,Q⟩:=mem_filter.mp K
  exact ⟨_,_,_,ij,il,jl,P,Q,rfl⟩

theorem affineLines (T:S∈lines r s p a b g):Affine S:=by
  obtain ⟨i,j,l,_,_,_,_,_,rfl⟩:=lineSet T
  exact affineHits _ _ _ _

omit [Fact p.Prime] in
theorem avoidsLines :
    Avoids (lines r s p a b g) x ↔
      ∀i j l,i≠j → i≠l → j≠l → Line r s (g i) (g j) (g l) →
        ¬Line (p^a) (p^(b+1)) (add p b (g i) (x i)) (add p b (g j) (x j))
          (add p b (g l) (x l)):=by
  constructor
  · intro K i j l ij il jl P L
    apply K (hits g p a b i j l) _ L
    exact mem_image.mpr ⟨(i,j,l),mem_filter.mpr ⟨mem_univ _,ij,il,jl,P,drop L⟩,rfl⟩
  intro K S T
  obtain ⟨i,j,l,ij,il,jl,P,_,rfl⟩:=lineSet T
  exact K i j l ij il jl P

#print axioms affineLines
#print axioms avoidsLines

end Repair

end Torus.Compression
