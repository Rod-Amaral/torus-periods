import TorusFiveArborViewFlip
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Trine
variable {c t b i j k l v r u α β γ:ZMod p}
local notation "F" => ZMod p

theorem twice (H:5<p) (T:¬Arc r (-1) 1 (r+u)) (P:t^2+1=0) (E:r+u=2*t) (Z:u≠r-1):False:=by
  rcases flip₁ H T with K|K|K
  · apply (nz H).2
    linear_combination 4*P-(2*t-1)*(K-E)
  · apply (nz H).2
    linear_combination 4*P-(2*t+1)*(K-E)
  exact Z K

theorem stuck (H:5<p) (V:Valid r u) (L:¬Swap r u):Hex r u:=by
  obtain ⟨A,B,C⟩:=not_or.mp L |>.imp_right not_or.mp
  rcases flip₂ V B with E|E <;>rcases flip₃ V C with Q|Q
  · exfalso
    apply (nz H).1
    linear_combination Q-E
  · exfalso
    apply twice (t:=r) H A
    · linear_combination Q-r*E
    · linear_combination E
    intro W
    apply one_ne_zero (α:=F)
    linear_combination W-E
  · exfalso
    apply twice (t:=r-1) H A
    · linear_combination E-(r-1)*Q
    · linear_combination Q
    intro W
    apply one_ne_zero (α:=F)
    linear_combination Q-W
  have K:u=r-1:=by linear_combination Q-E
  exact ⟨K,by linear_combination Q-r*K⟩

theorem Hex.blocks (H:Hex r u):¬Permute r u:=by
  rcases H with ⟨A,B⟩
  rintro ((L|L|L)|L|L|L)
  · apply L.2.2.2
    linear_combination A
  · apply L.2.2.2
    linear_combination B+(r-1)*A
  · apply L.2.2.2
    linear_combination -B-r*A
  · exact L.1 rfl
  · apply L.2.2.1
    linear_combination A
  exact L.2.1 A

local instance : Fact (Nat.Prime 5):=⟨by decide⟩
set_option synthInstance.maxSize 5000 in
set_option maxHeartbeats 1600000 in
theorem five_enum {r u:ZMod 5} (V:Valid r u): (¬Swap r u → Hex r u ∨ Five r u) ∧
    (Five r u → ¬Permute r u):=by
  have C:∀x y:ZMod 5,¬Valid x y ∨
      ((Swap x y ∨ Hex x y ∨ Five x y) ∧ ¬(Five x y ∧ Permute x y)):=by
    unfold Valid Hex Five Permute Swap Arc
    decide +kernel
  obtain ⟨A,B⟩:=(C _ _).resolve_left (not_not.mpr V)
  exact ⟨fun L=>A.resolve_left L,fun L M=>B ⟨L,M⟩⟩

end Trine

end View

end Switch

end Torus.Compression.Repair.Prune
