import TorusFiveArborOffsetTest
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

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

namespace Forge
open Build
variable {x y z:ℤ×ℕ} {a₁ a₂ a₃:ℕ} {v₁ v₂:ℤ}

theorem equal (H:0<h) (K:0<k) (T:0<t):
    Realizes p k h t t t ↔ t≤Scale.maximum p h k:=by
  rw [exact_sizes H T T T,←Scale.test H K T]
  refine and_iff_right_of_imp ?_
  rintro ⟨d,D,W⟩
  have:=Nat.zero_le ((units p h t-1)/p^d)
  have:=Nat.zero_le ((t-1)/p^d)
  exact Build.upper D (by omega)

theorem examples :
    Realizes 3 2 1 6 4 4 ∧ ¬Realizes 3 2 1 7 4 4 ∧
    Realizes 3 2 2 9 4 5 ∧ ¬Realizes 3 2 1 4 4 5 ∧
    Realizes 2 3 1 4 4 4 ∧ ¬Realizes 2 3 1 5 5 5:=by
  repeat' rw [exact_sizes (by decide) (by decide) (by decide) (by decide)]
  refine ⟨⟨by decide,0,by decide,by decide⟩,?_,⟨by decide,0,by decide,by decide⟩,?_,
    ⟨by decide,2,by decide,by decide⟩,?_⟩
  all_goals
    rintro ⟨_,d,D,W⟩
    interval_cases d <;>norm_num [Sums.units] at W

#print axioms equal
#print axioms examples

end Forge

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
