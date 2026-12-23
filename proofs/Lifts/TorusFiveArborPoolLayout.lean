import TorusFiveArborPoolSlope
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SectionLine
variable {F:ι→Point} {x y u v:ℤ}

namespace Lift
open Torus.Chain Torus.Compression.Pivot Torus.Compression.Pivot.Majority.Rays.Fan
variable {F₀ G:ι→ℤ} {I:Finset ι} {U₀ V₀ W₀:ℤ} {x₀ y₀ z₀:ℕ}

structure Layout (p k:ℕ) (I:Finset ι) (u v:ι→ℕ):Prop where
  row:∀i∈I,u i<p^k
  col:∀i∈I,v i<p^k
  unique:∀i∈I,∀j∈I,i≠j → u i=u j → v i≠v j
  clear:Clear p k (fun i=>↑(u i)) (fun i=>↑(v i)) I
  two:∀i∈I,∀j∈I,∀l∈I,u i≠u j → u j≠u l → u l≠u i →
    ¬((u i:ℤ)≡u j [ZMOD p] ∧ (u j:ℤ)≡u l [ZMOD p])

variable {u₁ v₁:ι→ℕ}

theorem Layout.pointed (O:Layout p k I u₁ v₁)
    (P:Feasible p k h z) (K:0<k) (H:k≤h)
    (X:i∈I) (Y:j∈I) (Z:l∈I) (A:i≠j) (B:i≠l) (C:j≠l)
    (T:Line (p^k) (p^(k+h)) (high p k z (u₁ i) (v₁ i))
      (high p k z (u₁ j) (v₁ j)) (high p k z (u₁ l) (v₁ l))):
    u₁ i≠u₁ j ∧ (u₁ i:ℤ)≡u₁ j [ZMOD p]:=by
  constructor
  · intro J
    have V:=O.unique _ X _ Y A J
    rw [←J] at T
    by_cases D:u₁ i=u₁ l
    · have R:=O.unique _ X _ Z B D
      have W:=O.unique _ Y _ Z C (J.symm.trans D)
      rw [←D] at T
      exact same P (O.col _ X) (O.col _ Y) (O.col _ Z) V R W T
    have L:¬(u₁ i:ℤ)≡u₁ l [ZMOD (p:ℤ)^k]:=by
      rw [←Int.natCast_pow,Int.natCast_modEq_iff]
      exact fun J=>D (J.eq_of_lt_of_lt (O.row _ X) (O.row _ Z))
    exact pair P.lip H L (O.col _ X) (O.col _ Y) V T
  by_contra N
  obtain ⟨_,_,Q,R,S⟩:=slope (F₀:=fun i=>(u₁ i:ℤ)) (g:=v₁)
    (i:=i) (j:=j) (l:=l) K N T
  exact O.clear _ X _ Y _ Z A B C _ _ Q R S

theorem Layout.cap (O:Layout p k I u₁ v₁) (P:Feasible p k h z) (K:0<k) (H:k≤h):
    Cap (p^k) (p^(k+h)) (fun i:I=>high p k z (u₁ i.val) (v₁ i.val)):=by
  intro i j l A B C T
  have U:=O.pointed P K H i.property j.property l.property (fun F=>A (Subtype.ext F))
    (fun F=>B (Subtype.ext F)) (fun F=>C (Subtype.ext F)) T
  have V:=O.pointed P K H j.property l.property i.property (fun F=>C (Subtype.ext F))
    (fun F=>A (Subtype.ext F.symm)) (fun F=>B (Subtype.ext F.symm)) (rotateLine T)
  have W:=O.pointed P K H l.property i.property j.property (fun F=>B (Subtype.ext F.symm))
    (fun F=>C (Subtype.ext F.symm)) (fun F=>A (Subtype.ext F)) (rotateLine (rotateLine T))
  exact O.two _ i.property _ j.property _ l.property U.1 V.1 W.1 ⟨U.2,V.2⟩

#print axioms Layout.cap

end Lift

end SectionLine

end Torus.Compression
