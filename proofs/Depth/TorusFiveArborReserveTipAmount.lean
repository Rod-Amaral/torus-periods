import TorusFiveArborReserveTipAvoid
namespace Torus.Pencil.Arbor.Depth.Tip
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}
open Torus.Pencil.Arbor.Depth.Lens
open Torus.Pencil.Arbor.Depth.Reserve
variable {o h₀ j₀:ZMod 3}

theorem amount (L:Lip 3 z) (T:Tint 3 6 2 z f)
    (G:378≤groupSize 3 6 f A)
    (Q:135≤groupSize 3 5 (f ∘ put i) A) (J:54≤groupSize 3 4 (f ∘ put i ∘ put l) A)
    (K:Gain 5 3 (child z i) (f ∘ put i) A)
    (X:x<27) (C:f (put i (put l (put o x)))=A):
    729≤∑w∈Torus.Tree.Allowed 3 5,outside (w.1+3) w.2 z i l o x:=by
  have P:PartialPrefix 3 6 3 z f A:=fun _ U E _ V F₁=>(T.diff U V).mp (E.trans F₁.symm)
  have B:=late_charge L P (put_lt l (put_lt o X)) (i:=i) C 4
  have D:=late_charge (L.sub i) K.share (put_lt o X) (i:=l) C 4
  have E:=late_charge (Lip.sub (L.sub i) l) (K.down l).share X (i:=o) C 4
  have R:groupSize 3 3 (((f ∘ put i) ∘ put l) ∘ put o) A≤27:=
    (card_filter_le _ _).trans (by rw [card_range];decide)
  have U:Duet.late 6 4 3 z (put i (put l (put o x)))=
      (∑w∈Torus.Tree.Allowed 3 5,outside (w.1+3) w.2 z i l o x)+27*Duet.late 3 4 3 (tip z i l o) x:=by
    unfold Duet.late
    simp_rw [outside_eq L]
    rw [sum_add_distrib,←mul_sum]
  change 54≤groupSize 3 4 ((f ∘ put i) ∘ put l) A at J
  unfold tip at U
  norm_num only at B D E
  omega

end Torus.Pencil.Arbor.Depth.Tip
