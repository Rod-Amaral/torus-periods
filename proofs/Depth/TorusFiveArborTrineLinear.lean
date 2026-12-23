import TorusFiveArborTrinePrivate
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}

structure Slim (m d q:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A r:F):Prop where
  agree: PartialPrefix 3 (m+1) d z f A
  bound: ∀x<3^(m+1),f x=A → load (m+1) d r z x≤q

def weight (m:ℕ) (f:ℕ→F) (A:F) (g:F→ℕ→F) (i B:F):ℕ:=
  (((range (3^m)).filter fun x=>f (put i x)=A).filter fun x=>g i x=B).card

theorem weight_sum (m:ℕ) (f:ℕ→F) (A:F) (g:F→ℕ→F) (i:F):
    groupSize 3 m (f ∘ put i) A=∑B:F,weight m f A g i B:=by
  exact card_eq_sum_card_fiberwise (f:=g i) (fun _ _=>mem_univ _)

theorem weight_here (g:F→ℕ→F) (X:x<3^m) (U:f (put i x)=A):0<weight m f A g i (g i x):=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr X,U⟩,rfl⟩⟩

theorem Slim.apart (H:Slim (m+1) d q z f A r) (L:Lip 3 z)
    (g:F→ℕ→F) (hit:∀i l:F,l≠i→∀x<3^(m+1),∀y<3^(m+1),f (put i x)=A→f (put l y)=A→
      g l y=g i x→matchAt 3 d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x))):
    Apart (weight (m+1) f A g) q:=by
  intro l i N B U
  by_contra Z
  obtain ⟨x,X⟩:=card_pos.mp (Nat.pos_of_ne_zero Z)
  obtain ⟨K,G⟩:=mem_filter.mp X
  obtain ⟨R,C⟩:=mem_filter.mp K
  have V:=H.bound _ (put_lt i (mem_range.mp R)) C
  rw [load_step L] at V
  have W:mass 3 (m+1) d z i x r l≤cross (m+1) d r z i x:=
    single_le_sum (f:=mass 3 (m+1) d z i x r) (fun _ _=>Nat.zero_le _) (mem_univ l)
  have Y:(Duet.hits m d z i l x r).card≤q:=by
    unfold Duet.hits
    rw [card_filter]
    exact W.trans ((Nat.le_add_right _ _).trans V)
  apply U.not_ge
  apply le_trans _ Y
  apply card_le_card
  intro y M
  obtain ⟨J,T⟩:=mem_filter.mp M
  obtain ⟨D,E⟩:=mem_filter.mp J
  exact mem_filter.mpr ⟨D,N.symm,hit _ _ N.symm _ (mem_range.mp R) _ (mem_range.mp D) C E (T.trans G.symm)⟩
end Torus.Pencil.Arbor.Depth.Trine
