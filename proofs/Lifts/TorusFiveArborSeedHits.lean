import TorusFiveArborSeedStep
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

noncomputable def hits (m t:ℕ) (z:ℕ→ℤ) := (range (3^m)).filter (Good 3 m t z)

theorem one_hit (H:Feasible 3 (m+1) n z) (K:Prefix 3 (m+1) t z):
    1≤(hits m t z).card:=by
  obtain ⟨x,X,U⟩:=Last.universal H K
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr X,U⟩⟩

theorem keep (H:Feasible 3 (m+2) n z) (K:Prefix 3 (m+2) (t+1) z)
    (U:¬marked m (ink 3 (m+1) (t+1) z) I) (X:x∈hits m t (child z I)):
    put I x∈hits (m+1) (t+1) z:=by
  obtain ⟨W,V⟩:=mem_filter.mp X
  have B:=mem_range.mp W
  refine mem_filter.mpr ⟨mem_range.mpr (put_lt I B),
    step H (put_lt I B) K (by omega) (by omega) ?_ (fun A=>U ⟨x,B,A⟩)⟩
  rw [Nat.add_sub_cancel]
  exact V.up H.lip

theorem keep_one (H:Feasible 3 (m+2) n z) (K:Prefix 3 (m+2) (t+1) z)
    (U:¬marked m (ink 3 (m+1) (t+1) z) I):
    (hits m t (child z I)).card≤(hits (m+1) (t+1) z).card:=by
  apply card_le_card_of_injOn (put I) (fun _ X=>keep H K U X)
  intro x _ y _ E
  simpa only [put_div] using congrArg (fun u:ℕ=>u/3) E

theorem keep_more (L:Lip 3 z) (i:ZMod 3):
    (hits m t (child z i)).card≤(hits (m+1) t z).card:=by
  apply card_le_card_of_injOn (put i)
  · intro x X
    obtain ⟨W,V⟩:=mem_filter.mp X
    exact mem_filter.mpr ⟨mem_range.mpr (put_lt i (mem_range.mp W)),V.up L⟩
  intro x _ y _ E
  simpa only [put_div] using congrArg (fun u:ℕ=>u/3) E

theorem keep_all (H:Feasible 3 (m+2) n z) (K:Prefix 3 (m+2) (t+1) z)
    (U:∀i:ZMod 3,¬marked m (ink 3 (m+1) (t+1) z) i):
    (∑i:ZMod 3,(hits m t (child z i)).card)≤(hits (m+1) (t+1) z).card:=by
  simp only [hits,card_filter]
  rw [sum_digits]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro x X
  split
  next v=>
    exact le_of_eq (ite_eq_left (mem_filter.mp
      (keep H K (U i) (mem_filter.mpr ⟨X,v⟩))).2).symm
  exact Nat.zero_le _

end Digit

end Three

end Last

end Torus.Chain.Canopy
