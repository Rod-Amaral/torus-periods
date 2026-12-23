import TorusFiveArborSeedEarly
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

theorem Early.down (E:Early (m+1) c z) (L:Lip 3 z)
    (K:Prefix 3 (m+2) (m+1) z) (B:c≤m) (i:ZMod 3):Early m c (child z i):=by
  intro x X
  obtain ⟨d,D,r,R,A⟩:=E _ (put_lt i X)
  rw [load_step L,noDebit (K.lower (show d+1≤m+1 by omega)) X R,zero_add] at A
  exact ⟨d,D,r,R,by omega⟩

theorem Early.peel (E:Early m c z) (L:Lip 3 z) (Q:Quiet 3 (m+1) z):
    0<c ∧ Early m (c-1) (Torus.Tree.cut 3 (m+1) z):=by
  have U (x:ℕ) (X:x<3^(m+1)):∃d,d+1≤c ∧ ∃r:ZMod 3,r≠0 ∧
      0<load (m+1) d r (Torus.Tree.cut 3 (m+1) z) x:=by
    obtain ⟨d,D,r,R,A⟩:=E _ X
    cases d with
    | zero=>rw [Q _ X _ (mem_units.mpr R)] at A;omega
    | succ d=>exact ⟨d,D,r,R,by rw [←shift_load L Q d r X];exact A⟩
  obtain ⟨d,D,_⟩:=U 0 (by positivity)
  refine ⟨by omega,?_⟩
  intro x X
  obtain ⟨e,V,W⟩:=U _ X
  exact ⟨e,by omega,W⟩

theorem one_color (K:Prefix 3 (m+1) m z) (V:¬varied m (paint 3 m z)):
    Prefix 3 (m+1) (m+1) z:=by
  intro x X y Y
  apply equal_tint (K x X y Y)
  obtain ⟨u,U,i,rfl⟩:=split_slot X
  obtain ⟨v,W,j,rfl⟩:=split_slot Y
  exact Classical.byContradiction fun N=>V ⟨v,W,u,U,j,i,N⟩

theorem drop_prefix (L:Lip 3 z) (K:Prefix 3 (m+1) (m+1) z):
    Prefix 3 (m+1) m (Torus.Tree.cut 3 (m+1) z):=by
  intro x X y Y
  have V:=K x X y Y
  rw [pow_succ',cut_diff L (quiet_prefix L K) X Y] at V
  exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp V

theorem catch_cut (L:Lip 3 z) (Q:Quiet 3 (m+1) z)
    (X:x∈catchRows m (Torus.Tree.cut 3 (m+1) z)):Good 3 m (m+1) z x:=by
  obtain ⟨B,α,β,N,T⟩:=mem_filter.mp X
  have V:=mem_range.mp B
  refine ⟨α,β,N,?_⟩
  rw [cut_diff L Q (slot_lt V α) (slot_lt V β),←Nat.add_assoc,pow_succ']
  exact mul_dvd_mul_left _ T

end Three

end Last

end Torus.Chain.Canopy
