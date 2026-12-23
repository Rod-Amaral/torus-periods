import TorusFiveArborPackTest
import TorusFiveArborRepairHazards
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

open Torus.Compression.Packing

omit [Fact p.Prime] in
theorem Realizes.sep {Y₀:ι→ℤ} (W:Realizes s p (a+d) g x Y₀):
    Separated p a (d+1) (fun i=>((g i).1,Y₀ i)) ↔
      Separated p a (d+1) (fun i=>add p (a+d) (g i) (x i)):=by
  have B (i:ι):Y₀ i≡(add p (a+d) (g i) (x i)).2 [ZMOD (p:ℤ)^(a+(d+1))]:=by
    rw [←add_assoc,←Int.natCast_pow]
    exact W.newY _
  constructor
  · intro K i j ij
    have H:=(K _ _ ij).change (C:=add p (a+d) (g j) (x j)) (Int.ModEq.refl _) (B j)
    exact (H.symm.change (C:=add p (a+d) (g i) (x i)) (Int.ModEq.refl _) (B i)).symm
  intro K i j ij
  have H:=(K _ _ ij).change (C:=((g j).1,Y₀ j)) (Int.ModEq.refl _) (B j).symm
  exact (H.symm.change (C:=((g i).1,Y₀ i)) (Int.ModEq.refl _) (B i).symm).symm

variable [Fintype ι]

theorem recode (co:(r*s).Coprime p):
    Recode r s p a (a+d) (d+1) g ↔ ∃x,Avoids (hazards r s p a d g) x:=by
  constructor
  · rintro ⟨Y,T,H,Q⟩
    obtain ⟨x,W⟩:=digits T
    rw [←add_assoc] at H
    exact ⟨x,avoidsHazards.mpr ⟨(W.cap co).mp H,W.sep.mp Q⟩⟩
  rintro ⟨x,H⟩
  obtain ⟨Y,W⟩:=realize co (a+d) g x
  obtain ⟨C,B⟩:=avoidsHazards.mp H
  exact ⟨Y,W.oldY,by rw [←add_assoc];exact (W.cap co).mpr C,W.sep.mpr B⟩

theorem trapped (co:(r*s).Coprime p):
    ¬Recode r s p a (a+d) (d+1) g ↔ ∃G⊆hazards r s p a d g,Core G:=by
  rw [recode co]
  exact core_iff (fun _ T=>affineHazards T)

theorem repair (co:(r*s).Coprime p) (K:Peels (hazards r s p a d g)):
    Recode r s p a (a+d) (d+1) g:=
  (recode co).mpr (solve (fun _ T=>affineHazards T) K)

theorem base {g:Fin t→Point} (co:(r*s).Coprime p) (K:Peels (hazards r s p a d g)):
    Base r s p a (d+1) t:=by
  obtain ⟨_,_,G,S⟩:=repair co K
  exact ⟨_,G,S⟩

#print axioms recode
#print axioms trapped
#print axioms base

end Repair

end Torus.Compression
