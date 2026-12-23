import TorusFiveArborBoxOne
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

theorem peel {W:Finset ι} (H:AffineTest m (k+1) f V) (Y:W⊆V)
    (A:AffineTest m 1 f W):AffineTest m k f (V \ W):=by
  intro t c
  apply Nat.add_right_cancel (m:=1)
  rw [←H t c,←A t c,pick,pick,pick,card_filter,card_filter,card_filter]
  exact sum_sdiff Y

theorem Separates.restrict (J:Separates m f V) {W:Finset ι} (Y:W⊆V):
    Separates m f W:=by
  intro p P t c
  exact (J p P t c).mono (by
    intro x h
    obtain ⟨A,B⟩:=mem_filter.mp h
    exact mem_filter.mpr ⟨Y A,B⟩)

inductive Layers (m:ℕ) (f:ι→Point):ℕ→Finset ι→Prop
  | none:Layers m f 0 ∅
  | next {k:ℕ} {V W:Finset ι}:W⊆V → AffineTest m 1 f W →
      Layers m f k (V \ W) → Layers m f (k+1) V

theorem splitAll (N:0<m) (H:AffineTest m k f V) (J:Separates m f V):
    Layers m f k V:=by
  induction k generalizing V with
  | zero=>
    rcases V.eq_empty_or_nonempty with h|⟨x,h⟩
    · rw [h];exact .none
    have X:=H 0 (f x).1
    exact False.elim (notMem_empty x ((card_eq_zero.mp X) ▸
      (show x∈pick m (fun y=>0*y+(f x).1) f V from mem_filter.mpr ⟨h,by simp⟩)))
  | succ k ih=>
    obtain ⟨x,h⟩:=card_pos.mp (show 0<(pick m (fun y=>0*y+0) f V).card by rw [H];omega)
    obtain ⟨W,Y,_,A⟩:=one N H J (mem_filter.mp h).1
    exact .next Y A (ih (peel H Y A) (J.restrict sdiff_subset))

#print axioms splitAll

end Box

end Torus.Projection
