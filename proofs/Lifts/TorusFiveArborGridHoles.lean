import TorusFiveArborGridPrivate
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

namespace Grid
variable {Y:ℕ→ZMod 3} {D E R S₁ T₁ W:ZMod 3}

theorem Board.unique (H:Board m z) (U:privateAt m (tilt (color m z) R) I)
    (V:privateAt m (tilt (color m z) S₁) I):R=S₁:=by
  obtain ⟨a,A⟩:=U.holes
  obtain ⟨b,B⟩:=V.holes
  have E (j:ZMod 3) (N:j≠I):a+R*j=b+S₁*j:=hole.eq (H.wide _) (A j N) (B j N)
  have L:=E (I+1) (by simp)
  have W:=E (I+2) (by simpa using (by decide:(2:ZMod 3)≠0))
  linear_combination W-L

theorem Board.changes (H:Board m z) (i:ZMod 3):varied m (color m z) i:=by
  by_contra B
  exact zero_ne_one (H.unique (H.every B 0) (H.every B 1))

theorem Board.omits (H:Board m z) (i:ZMod 3):∃a:ZMod 3,hole m (color m z) i a:=by
  choose f F using H.each
  have G:Function.Injective f:=by
    intro x y E
    apply H.unique (F x)
    rw [E]
    exact F y
  obtain ⟨r,R⟩:=Finite.surjective_of_injective G (i+1)
  obtain ⟨a,A⟩:=(F r).holes
  exact ⟨_,A i (by simp [R])⟩

def cell (m:ℕ) (Y:ℕ→ZMod 3) (i a:ZMod 3):Finset ℕ:=
  (range (3^(m+1))).filter fun x=>Y (put i x)=a

theorem cell_sub (m:ℕ) (Y:ℕ→ZMod 3) (i a:ZMod 3):cell m Y i a ⊆ range (3^(m+1)):=
  filter_subset _ _

theorem hole.cover (B:hole m Y I A) (N:D≠A) (V:E≠A) (W:D≠E):
    (cell m Y I D).card+(cell m Y I E).card=3^(m+1):=by
  have G:Disjoint (cell m Y I D) (cell m Y I E):=by
    apply disjoint_left.mpr
    intro x X U
    exact W ((mem_filter.mp X).2.symm.trans (mem_filter.mp U).2)
  have P:cell m Y I D ∪ cell m Y I E=range (3^(m+1)):=by
    refine Subset.antisymm (union_subset (cell_sub _ _ _ _) (cell_sub _ _ _ _)) ?_
    intro x X
    have T:∀a b c d:ZMod 3,¬(b≠a ∧ c≠a ∧ b≠c ∧ d≠a ∧ d≠b ∧ d≠c):=by decide
    by_cases Q:Y (put I x)=D
    · exact mem_union_left _ (mem_filter.mpr ⟨X,Q⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨X,Classical.byContradiction
      fun F=>T A D E _ ⟨N,V,W,B x (mem_range.mp X),Q,F⟩⟩)
  rw [←card_union_of_disjoint G,P,card_range]

end Grid

end Three

end Last

end Torus.Chain.Canopy
