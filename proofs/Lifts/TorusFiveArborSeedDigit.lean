import TorusFiveArborSeedCut
import TorusFiveArborLastUniversal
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

open Torus.Pencil.Arbor Torus.Pencil.Arbor.Depth

namespace Digit

def ink (p m t:ℕ) (z:ℕ→ℤ) (x:ℕ) (α:ZMod p):ZMod p:=tint p t z (slot p m x α)

omit [Fact p.Prime] in
theorem ink_eq (m t:ℕ) (ξ:ZMod p):
    branch (ink p (m+1) (t+1) z) ξ=ink p m t (child z ξ):=by
  funext x α
  simp only [branch,ink,tint,child,slot_put]
  rw [Int.ediv_ediv_of_nonneg (by positivity),←pow_succ']

theorem longer (K:Prefix 3 (m+1) t z) (V:¬varied m (ink 3 m t z)):
    Prefix 3 (m+1) (t+1) z:=by
  intro x X y Y
  apply equal_tint (K x X y Y)
  obtain ⟨u,U,i,rfl⟩:=split_slot X
  obtain ⟨v,W,j,rfl⟩:=split_slot Y
  exact Classical.byContradiction fun N=>V ⟨v,W,u,U,j,i,N⟩

theorem down (E:Early (m+1) c z) (L:Lip 3 z)
    (K:Prefix 3 (m+2) (t+1) z) (B:c≤t) (i:ZMod 3):Early m c (child z i):=by
  intro x X
  obtain ⟨d,D,r,R,A⟩:=E _ (put_lt i X)
  rw [load_step L,noDebit (K.lower (show d+1≤t+1 by omega)) X R,zero_add] at A
  exact ⟨d,D,r,R,by omega⟩

theorem bound (E:Early m c z) (L:Lip 3 z) (K:Prefix 3 (m+1) t z):t≤m+c:=by
  induction m generalizing z t with
  | zero=>
    by_contra! B
    obtain ⟨d,D,r,R,A⟩:=E _ (put_lt (0:ZMod 3) (by decide:0<3^0))
    rw [load_step L,noDebit (K.lower (show d+1≤t by omega)) (by decide:0<3^0) R,zero_add] at A
    simp [load,wt] at A
  | succ m ih=>
    by_contra! B
    cases t with
    | zero=>omega
    | succ t=>
      have:=ih (down E L K (by omega) 0) (L.sub 0) (K.down L 0)
      omega

end Digit

end Three

end Last

end Torus.Chain.Canopy
