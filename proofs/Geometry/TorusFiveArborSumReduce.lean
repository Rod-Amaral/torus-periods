import TorusFiveArborSumAlign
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

def allowance (p:ℕ):ℕ→ℕ
  | 0=>0
  | k+1=>p^k

def Claim (ι:Type) (p k:ℕ) [Fact p.Prime]:Prop:=
  ∀{F G:ι→ℤ} {I J K E:Finset ι} {α β γ:ZMod p},Clear p k F G E →
    Fixed F I α → Fixed F J β → Fixed F K γ →
    I⊆E → J⊆E → K⊆E → I.Nonempty → J.Nonempty → K.Nonempty →
    α≠β → β≠γ → γ≠α → I.card+J.card+K.card≤p^k+allowance p k

theorem initial:Claim ι p 0:=by
  intro F G I J K E α β γ P A B C IE JE KE U V W D H R
  obtain ⟨i,X⟩:=U
  obtain ⟨j,Y⟩:=V
  obtain ⟨l,Z⟩:=W
  exact False.elim (P _ (IE X) _ (JE Y) _ (KE Z) (different A B D X Y)
    (different C A R Z X).symm (different B C H Y Z) 0 0
    (by simp [On,Int.modEq_iff_dvd]) (by simp [On,Int.modEq_iff_dvd]) (by simp [On,Int.modEq_iff_dvd]))

theorem small_cells (P:Clear p (k+1) F₀ G E)
    (A:Fixed F₀ I α) (B:Fixed F₀ J β) (C:Fixed F₀ K γ)
    (IE:I⊆E) (JE:J⊆E) (KE:K⊆E) (D:α≠β) (H:β≠γ) (V:γ≠α)
    (IH:Claim ι p k)
    (U:0<(cell G I (β-γ) μ).card) (R:0<(cell G J (γ-α) ν).card)
    (S:0<(cell G K (α-β) ξ).card) (L:μ+ν+ξ=0):
    (cell G I (β-γ) μ).card+(cell G J (γ-α) ν).card+(cell G K (α-β) ξ).card≤
      p^k+allowance p k:=by
  obtain ⟨t,c,Q,T,Y⟩:=align D H V L
  let W:=E.filter fun i=>On p 1 F₀ G i t.val c.val
  have P₁:=P.reduce (I:=W) (t₀:=t.val) (c₀:=c.val) (filter_subset _ _)
    (fun _ x=>(mem_filter.mp x).2)
  apply IH P₁ (A.cell G _ _) (B.cell G _ _) (C.cell G _ _) _ _ _
    (card_pos.mp U) (card_pos.mp R) (card_pos.mp S) D H V
  · exact fun _ X=>mem_filter.mpr ⟨IE (mem_filter.mp X).1,on_cell A (sub_ne_zero.mpr H) X Q⟩
  · exact fun _ X=>mem_filter.mpr ⟨JE (mem_filter.mp X).1,on_cell B (sub_ne_zero.mpr V) X T⟩
  exact fun _ X=>mem_filter.mpr ⟨KE (mem_filter.mp X).1,on_cell C (sub_ne_zero.mpr D) X Y⟩

/-- Three distinct first coordinates modulo p with at most two points
on every graph of an affine function modulo p^k. -/
theorem three (ι:Type) (k:ℕ):Claim ι p k:=by
  induction k with
  | zero=>exact initial
  | succ k ih=>
    intro F G I J K E α β γ P A B C IE JE KE U V W D H R
    have M:p*allowance p k≤p^k:=by cases k <;>simp [allowance,pow_succ']
    have T:=Sums.weighted M (exists_cell U G (β-γ))
      (exists_cell V G (γ-α)) (exists_cell W G (α-β))
      (limit P A B IE JE V D (sub_ne_zero.mpr H))
      (limit P B C JE KE W H (sub_ne_zero.mpr R))
      (limit P C A KE IE U R (sub_ne_zero.mpr D))
      (fun _ _ _=>small_cells P A B C IE JE KE D H R ih)
    rw [masses,masses,masses,add_mul,one_mul,←pow_succ'] at T
    exact T

#print axioms small_cells
#print axioms three

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
