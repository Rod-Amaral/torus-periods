import TorusFiveArborWordJoin
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

def Fits (ι:Type) (p k:ℕ) [Fact p.Prime]:Prop:=
  ∀{F G:ι→ℤ} {I J K E:Finset ι} {α β γ:ZMod p},Clear p k F G E →
    Fixed F I α → Fixed F J β → Fixed F K γ →
    I⊆E → J⊆E → K⊆E → I.Nonempty → J.Nonempty → K.Nonempty →
    α≠β → β≠γ → γ≠α → Fit p k I.card J.card K.card

theorem initialFit:Fits ι p 0:=by
  intro F G I J K E α β γ P A B C IE JE KE U V W D H R
  obtain ⟨i,X⟩:=U
  obtain ⟨j,Y⟩:=V
  obtain ⟨l,Z⟩:=W
  exact False.elim (P _ (IE X) _ (JE Y) _ (KE Z) (different A B D X Y)
    (different C A R Z X).symm (different B C H Y Z) 0 0
    (by simp [On,Int.modEq_iff_dvd]) (by simp [On,Int.modEq_iff_dvd]) (by simp [On,Int.modEq_iff_dvd]))

theorem fit_cells (P:Clear p (k+1) F₀ G E)
    (A:Fixed F₀ I α) (B:Fixed F₀ J β) (C:Fixed F₀ K γ)
    (IE:I⊆E) (JE:J⊆E) (KE:K⊆E) (D:α≠β) (H:β≠γ) (V:γ≠α)
    (IH:Fits ι p k)
    (U:0<(cell G I (β-γ) μ).card) (R:0<(cell G J (γ-α) ν).card)
    (S:0<(cell G K (α-β) ξ).card) (L:μ+ν+ξ=0):
    Fit p k (cell G I (β-γ) μ).card (cell G J (γ-α) ν).card (cell G K (α-β) ξ).card:=by
  obtain ⟨t,c,Q,T,Y⟩:=align D H V L
  let W:=E.filter fun i=>On p 1 F₀ G i t.val c.val
  have P₁:=P.reduce (I:=W) (t₀:=t.val) (c₀:=c.val) (filter_subset _ _)
    (fun _ x=>(mem_filter.mp x).2)
  apply IH P₁ (A.cell G _ _) (B.cell G _ _) (C.cell G _ _) _ _ _
    (card_pos.mp U) (card_pos.mp R) (card_pos.mp S) D H V
  · exact fun _ X=>mem_filter.mpr ⟨IE (mem_filter.mp X).1,on_cell A (sub_ne_zero.mpr H) X Q⟩
  · exact fun _ X=>mem_filter.mpr ⟨JE (mem_filter.mp X).1,on_cell B (sub_ne_zero.mpr V) X T⟩
  exact fun _ X=>mem_filter.mpr ⟨KE (mem_filter.mp X).1,on_cell C (sub_ne_zero.mpr D) X Y⟩

theorem fit (ι:Type) (k:ℕ):Fits ι p k:=by
  induction k with
  | zero=>exact initialFit
  | succ k ih=>
    intro F G I J K E α β γ P A B C IE JE KE U V W D H R
    rw [←masses G I (β-γ),←masses G J (γ-α),←masses G K (α-β)]
    apply Sums.merge (limit P A B IE JE V D (sub_ne_zero.mpr H))
      (limit P B C JE KE W H (sub_ne_zero.mpr R))
      (limit P C A KE IE U R (sub_ne_zero.mpr D))
    intro μ ν ξ T
    by_cases Q:0<(cell G I (β-γ) μ).card ∧ 0<(cell G J (γ-α) ν).card ∧
        0<(cell G K (α-β) ξ).card
    · exact fit_cells P A B C IE JE KE D H R ih Q.1 Q.2.1 Q.2.2 T
    exact Sums.empty Q

#print axioms fit

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
