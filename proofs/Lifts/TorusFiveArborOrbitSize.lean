import TorusFiveArborMeanPeriod
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Mean
open scoped Pointwise
variable {A₀ B₀ C₀:Finset (ZMod p)} {q u₁ v₁ t₁:ZMod p} {i₁ j₁:ℕ}

open Torus.Decomposition
variable {F G:ℕ→ZMod p} {C₁ C₂ C₃:ZMod p}

namespace Last
open Torus.Square
variable {T:ℕ→ZMod 3} {P₀:Finset ℕ}

theorem short_arc (O:2<p) (E:Digit.Spread P₀ F) (C:Digit.Arcs P₀ F G)
    (J:Digit.Spread P₀ (Digit.axis F G q)):P₀.card<p:=by
  by_contra! L
  have I:Set.InjOn F ↑P₀:=fun x X y Y K=>Classical.byContradiction fun N=>E _ X _ Y N K
  have A:P₀.image F=univ:=eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn I,card_univ,ZMod.card];exact L)
  have B:∀x:ZMod p,∃i∈P₀,F i=x:=fun x=>mem_image.mp (A.symm ▸ mem_univ x)
  choose g U V using B
  have R:Function.Injective g:=fun i j D=>by rw [←V i,←V j,D]
  let f:=fun x:ZMod p=>Digit.axis F G q (g x)
  have one (u) : (part f u).card ≤ 1 := by
    apply card_le_one.mpr
    intro i X j Y
    by_contra N
    exact J _ (U i) _ (U j) (R.ne N) ((mem_part.mp X).trans (mem_part.mp Y).symm)
  have cap (r u:ZMod p) : (part (Torus.Tree.shear f r) u).card ≤ 2 := by
    have H (i:ZMod p) : Torus.Tree.shear f r i=Digit.axis F G (q+r) (g i):=by
      simp only [Torus.Tree.shear,f,Digit.axis,V,add_mul,sub_add_eq_sub_sub]
    have K: ((part (Torus.Tree.shear f r) u).erase u).card≤1 := by
      apply card_le_one.mpr
      intro i A j B
      obtain ⟨N,D⟩:=mem_erase.mp A
      obtain ⟨M,W⟩:=mem_erase.mp B
      by_contra Q
      exact C _ (U u) _ (U i) _ (U j) (R.ne N.symm) (R.ne M.symm) (R.ne Q) (q+r)
        (by rw [←H,←H];exact (mem_part.mp D).symm)
        (by rw [←H,←H];exact (mem_part.mp W).symm)
    rw [card_erase_of_mem (mem_part.mpr rfl)] at K
    omega
  have T:=Torus.Tree.arc_repeats O f cap
  obtain ⟨u,U⟩:=card_pos.mp (show 0<(Torus.Tree.repeated f).card by omega)
  exact (one u).not_gt (by rw [(mem_filter.mp U).2];decide)

end Last

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
