import TorusFiveArborViewHex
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

namespace Trine
variable {c t b i j k l v r u α β γ:ZMod p}
local notation "F" => ZMod p

theorem either (H:5≤p) (V:Valid r u):
    (¬Swap r u ↔ Hex r u ∨ Five r u) ∧ (Permute r u ↔ Swap r u):=by
  have E:¬Swap r u → Hex r u ∨ Five r u:=by
    rcases H.eq_or_lt with G|G
    · subst p
      exact (five_enum V).1
    exact fun L=>.inl (stuck G V L)
  have B:Hex r u ∨ Five r u → ¬Permute r u:=by
    rintro (T|T)
    · exact T.blocks
    have M:=T.1
    subst p
    exact (five_enum V).2 T
  exact ⟨⟨E,fun M L=>B M (.inl L)⟩,
    ⟨fun Q=>Classical.byContradiction fun L=>B (E L) Q,Or.inl⟩⟩

theorem cube (L:Hex r u):(-r)^3=1:=by linear_combination -(r+1)*L.2

theorem ordinary (H:5<p) (M:p%3=2) (V:Valid r u):Swap r u:=by
  by_contra G
  have A:=stuck H V G
  have B:=ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr V.1)
  rw [show p-1=3*(p/3)+1 by omega,pow_succ,pow_mul,cube A,one_pow,one_mul] at B
  have N:((3:ℕ):ZMod p)≠0:=mt (ZMod.natCast_eq_zero_iff ..).mp
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  apply N
  norm_num
  linear_combination A.2+(r-2)*B

local instance : Fact (Nat.Prime 7):=⟨by decide⟩
local instance : Fact (Nat.Prime 5):=⟨by decide⟩

theorem exceptional_seven:∃r u:ZMod 7,Valid r u ∧ ¬Permute r u:=by
  refine ⟨3,2,?_,Hex.blocks ?_⟩
  · unfold Valid
    decide
  unfold Hex
  decide

theorem exceptional_five:∃r u:ZMod 5,Valid r u ∧ ¬Permute r u:=by
  have V:Valid (p:=5) 2 2:=by unfold Valid;decide
  exact ⟨2,2,V,(five_enum V).2 (by unfold Five;decide)⟩

end Trine

end View

end Switch

end Torus.Compression.Repair.Prune
