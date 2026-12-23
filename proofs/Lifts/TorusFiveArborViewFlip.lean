import TorusFiveArborViewRigid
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

def Arc (r i j k:ZMod p):Prop:=
  i≠j ∧ i≠k ∧ j≠k ∧ k-i≠r*(j-i)

def Valid (r u:ZMod p):Prop:=
  r≠0 ∧ r≠1 ∧ u≠0 ∧ u≠-1 ∧ r+u≠0

def Swap (r u:ZMod p):Prop:=
  Arc r (-1) 1 (r+u) ∨ Arc r u 0 r ∨ Arc r 0 (1+u) (r-1)

def Permute (r u:ZMod p):Prop:=
  Swap r u ∨ Arc r 0 0 (r+u) ∨ Arc r (-1) (1+u) r ∨ Arc r u 1 (r-1)

def Hex (r u:ZMod p):Prop:= u=r-1 ∧ r^2-r+1=0
def Five (r u:ZMod p):Prop:=p=5 ∧ ((u=r ∧ r^2+1=0) ∨ (u=r-2 ∧ (r-1)^2+1=0))

theorem nz (H:5<p): (2:F)≠0 ∧ (5:F)≠0:=by
  constructor
  · have K:((2:ℕ):ZMod p)≠0:=mt (ZMod.natCast_eq_zero_iff ..).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using K
  have K:((5:ℕ):ZMod p)≠0:=mt (ZMod.natCast_eq_zero_iff ..).mp
    (Nat.not_dvd_of_pos_of_lt (by decide) H)
  simpa using K

theorem flip₁ (H:5<p) (T:¬Arc r (-1) 1 (r+u)):
    r+u= -1 ∨ r+u=1 ∨ u=r-1:=by
  by_contra! L
  apply T
  refine ⟨?_,Ne.symm L.1,Ne.symm L.2.1,?_⟩
  · intro E
    apply (nz H).1
    linear_combination -E
  intro E
  apply L.2.2
  linear_combination E

theorem flip₂ (V:Valid r u) (T:¬Arc r u 0 r):
    u=r ∨ r-u+r*u=0:=by
  by_contra! L
  apply T
  exact ⟨V.2.2.1,L.1,Ne.symm V.1,by intro E;apply L.2;linear_combination E⟩

theorem flip₃ (V:Valid r u) (T:¬Arc r 0 (1+u) (r-1)):
    u=r-2 ∨ r*u+1=0:=by
  by_contra! L
  apply T
  refine ⟨?_,?_,?_,?_⟩
  · intro E
    apply V.2.2.2.1
    linear_combination -E
  · intro E
    apply V.2.1
    linear_combination -E
  · intro E
    apply L.1
    linear_combination E
  intro E
  apply L.2
  linear_combination -E

end Trine

end View

end Switch

end Torus.Compression.Repair.Prune
