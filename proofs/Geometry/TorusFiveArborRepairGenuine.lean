import TorusFiveArborRepairRoom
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

variable [Fintype κ]

/-- Every pair of lists has more partners than a pencil can hold. -/
def Popular (p a k d:ℕ) (f:ι→κ→Point) (σ:ι→κ):Prop:=
  ∀i j,i≠j → p^k<(copies p a d (f i (σ i)) (f i)).card+
    (copies p a d (f j (σ j)) (f j)).card

def NoVertical (r s p a:ℕ) (g:ι→Point):Prop:=
  ∀i j l,i≠j → i≠l → j≠l → Line r s (g i) (g j) (g l) →
    (p:ℤ)^a∣(g j).1-(g i).1 → (p:ℤ)^a∣(g l).1-(g i).1 → False

variable [Fintype ι]

theorem liveLines (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f)) (I:Constant r s f)
    (P:Popular p a k d f σ) (N:NoVertical r s p a (fun i=>f i (σ i)))
    (Q:S∈lines r s p a (a+d) (fun i=>f i (σ i))):Equation S:=by
  obtain ⟨i,j,l,ij,il,jl,Z,L,rfl⟩:=lineSet Q
  rcases farOr p a (f i (σ i)) (f j (σ j)) (f l (σ l)) with ⟨_,_,E⟩|⟨_,_,E⟩|⟨B,C⟩
  · exact Far.shape (g:=fun i=>f i (σ i)) E il jl L
      (live co H I ij il jl Z L E (P _ _ il) (P _ _ jl))
  · rw [switch]
    exact Far.shape (g:=fun i=>f i (σ i)) E ij jl.symm (swap L)
      (live co H I il ij jl.symm (swap Z) (swap L) E (P _ _ ij) (P _ _ jl.symm))
  exact False.elim (N _ _ _ ij il jl Z B C)

theorem genuine (co:(r*s).Coprime p) (ha:0<a)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f)) (I:Constant r s f)
    (P:Popular p a k d f σ) (N:NoVertical r s p a (fun i=>f i (σ i)))
    (R:Room p a d (fun i=>f i (σ i)))
    (Q:S∈hazards r s p a d (fun i=>f i (σ i))):Equation S:=by
  obtain ⟨V,U⟩:=mem_erase.mp Q
  rcases mem_union.mp U with T|T
  · exact liveLines co H I P N T
  obtain ⟨⟨i,j⟩,A,rfl⟩:=mem_image.mp T
  exact pair_shape ha R (mem_filter.mp A).2 V

#print axioms liveLines
#print axioms genuine

end Repair

end Torus.Compression
