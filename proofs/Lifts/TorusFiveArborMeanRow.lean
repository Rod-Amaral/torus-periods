import TorusFiveArborMeanDigit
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

structure Row (p a d:ℕ) (z:ℕ→ℤ) (x y o e:ℕ) (S:ℤ):Prop where
  left : x<p^(a+1)
  mid : y<p^(a+1)
  right : o<p^(a+1)
  xy : ¬Same p a x y
  xo : ¬Same p a x o
  yo : ¬Same p a y o
  low : e<a
  order : Exact p e ((y:ℤ)-x)
  rest : Same p e x o
  first : Meet p d (a+d) z S x y
  second : Meet p d (a+d) z S x o

noncomputable def factor (p e:ℕ) [Fact p.Prime] (x y:ℕ):ZMod p:=Digit.first p e y-Digit.first p e x

noncomputable def det (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x y o e:ℕ) (S:ℤ):ZMod p:=
  factor p e y o*digit p a d z S x+factor p e o x*digit p a d z S y+
    factor p e x y*digit p a d z S o

theorem single (U:Digit.first p e x≠Digit.first p e y)
    (H:det p a d z x y o e S=0):
    ∃R:ℤ,digit p a d z S y-digit p a d z S x=(R:ZMod p)*factor p e x y ∧
      digit p a d z S o-digit p a d z S x=(R:ZMod p)*factor p e x o:=by
  let c:=(digit p a d z S y-digit p a d z S x)/factor p e x y
  have K:factor p e x y≠0:=sub_ne_zero.mpr U.symm
  have L:(c.val:ZMod p)=c:=by simp
  refine ⟨c.val,?_⟩
  rw [Int.cast_natCast,L]
  refine ⟨(div_mul_cancel₀ _ K).symm,?_⟩
  dsimp only [c]
  rw [div_mul_eq_mul_div,eq_div_iff K]
  unfold det factor at H
  unfold factor
  linear_combination H

theorem vanish_on (M:Meet p d (a+1+d) z S x y) (N:Meet p d (a+1+d) z S x o) (e:ℕ):
    det p a d z x y o e S=0:=by
  have B:Meet p d (a+d) z S x y:=Int.ModEq.of_dvd (pow_dvd_pow _ (by omega:a+d≤a+1+d)) M
  have C:Meet p d (a+d) z S x o:=Int.ModEq.of_dvd (pow_dvd_pow _ (by omega:a+d≤a+1+d)) N
  rw [det,←(equal B).mp M,←(equal C).mp N]
  unfold factor
  ring

theorem Row.excludes (D:Row p a d z x y o e S) (H:Across p a d z):
    det p a d z x y o e S≠0:=by
  intro T
  obtain ⟨R,A,B⟩:=single (first_split D.order) T
  exact H _ D.left _ D.mid _ D.right D.xy D.xo D.yo _
    ((upper D.low.le D.order.1 D.first R).mpr A) ((upper D.low.le D.rest D.second R).mpr B)

omit [Fact p.Prime] in
theorem Row.replace (D:Row p a d z x y o e S) (P:Low p a d z w):Row p a d w x y o e S:=
  {D with first:=next P D.left D.mid D.first,second:=next P D.left D.right D.second}

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
