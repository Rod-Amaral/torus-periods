import TorusFiveArborRepairPair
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

noncomputable def pairs (p a d:ℕ) (g:ι→Point):Finset (Event ι p):=
  ((univ:Finset (ι×ι)).filter (fun (i,j)=>i≠j)).image (fun (i,j)=>clash p a d g i j)

noncomputable def hazards (r s p a d:ℕ) (g:ι→Point):Finset (Event ι p):=
  (lines r s p a (a+d) g ∪ pairs p a d g).erase ∅

theorem affineHazards (T:S∈hazards r s p a d g):Affine S:=by
  rcases mem_union.mp (mem_erase.mp T).2 with Q|Q
  · exact affineLines Q
  obtain ⟨⟨i,j⟩,_,rfl⟩:=mem_image.mp Q
  exact affineClash _ _ _ _ _ _

omit [Fact p.Prime] in
theorem avoidsPairs :
    Avoids (pairs p a d g) x ↔ Separated p a (d+1) (fun i=>add p (a+d) (g i) (x i)):=by
  constructor
  · intro H i j ij
    by_contra N
    exact H _ (mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ij⟩,rfl⟩) N
  intro K S Q
  obtain ⟨⟨i,j⟩,P,rfl⟩:=mem_image.mp Q
  exact fun H=>H (K i j (mem_filter.mp P).2)

omit [Fact p.Prime] in
theorem avoidsHazards :
    Avoids (hazards r s p a d g) x ↔ Avoids (lines r s p a (a+d) g) x ∧
      Separated p a (d+1) (fun i=>add p (a+d) (g i) (x i)):=by
  rw [←avoidsPairs]
  constructor
  · intro H
    have B:Avoids (lines r s p a (a+d) g ∪ pairs p a d g) x:=by
      intro S T Y
      exact H _ (mem_erase.mpr ⟨Set.ne_empty_iff_nonempty.mpr ⟨_,Y⟩,T⟩) Y
    exact ⟨fun _ T=>B _ (mem_union_left _ T),fun _ T=>B _ (mem_union_right _ T)⟩
  rintro ⟨I,J⟩ S T
  exact (mem_union.mp (mem_erase.mp T).2).elim (I S) (J S)

#print axioms affineHazards
#print axioms avoidsHazards

end Repair

end Torus.Compression
