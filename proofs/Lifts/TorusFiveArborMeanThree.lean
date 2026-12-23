import TorusFiveArborMeanRules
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

variable {L Q:Form p}

theorem with_pair {x y z:ZMod p} (O:2<p) (A:A₀.card=2) (B:B₀.card=1) (C:C₀.card=1)
    (X:x∈A₀) (Y:y∈B₀) (Z:z∈C₀) (T:center A₀+center B₀+center C₀=0)
    (U:x+y+z=0):False:=by
  rw [member_one B Y,member_one C Z] at T
  exact two A X O (by linear_combination T-U)

theorem at_three {A B C:Finset (ZMod 3)} (P:A.Nonempty) (Q:B.Nonempty) (R:C.Nonempty):
    Clear A B C ↔ Rules A B C:=by
  refine ⟨rules (by decide) P Q R,?_⟩
  rintro ⟨K,E,F⟩ x X y Y z Z T
  have I:=card_pos.mpr P
  have J:=card_pos.mpr Q
  have L:=card_pos.mpr R
  by_cases G:A.card+B.card+C.card=3
  · apply F G
    rwa [member_one (by omega:A.card=1) X,member_one (by omega:B.card=1) Y,
      member_one (by omega:C.card=1) Z]
  have H:=E (by omega)
  rcases (by omega:A.card=2 ∨ B.card=2 ∨ C.card=2) with M|M|M
  · exact with_pair (by decide) M (by omega:B.card=1) (by omega:C.card=1) X Y Z H T
  · exact with_pair (by decide) M (by omega:A.card=1) (by omega:C.card=1) Y X Z
      (by rw [add_comm _ (center A),H]) (by rw [add_comm _ x,T])
  exact with_pair (by decide) M (by omega:A.card=1) (by omega:B.card=1) Z X Y
    (by rw [add_assoc,add_comm,H]) (by rw [add_assoc,add_comm,T])

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
