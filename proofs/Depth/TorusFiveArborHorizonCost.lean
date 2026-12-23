import TorusFiveArborHorizonGuest
import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth.Horizon
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {S : ZMod p → Finset (ZMod p)} {C D : ZMod p}
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
open Torus.Pencil.Arbor.Depth.Tangent
open Torus.Pencil.Arbor.Depth.Cluster

open Torus.Pencil.Arbor.Depth.Narrow
variable {v₁ v₂ v₃ : ZMod p → ZMod p}
open Torus.Chain.Canopy Torus.Compression.Pivot.Majority.Rays.Fan.Tall
open Torus.Pencil.Arbor.Depth.Harbor

noncomputable section

variable {U:Finset ℕ}
theorem Table.bill (T:Table p m z A B) (X:x<p^m)
    (Q:∀y∈U,∃r:F,external p m z A x y r):
    #U≤#(visit p m z A x)*p^m:=by
  obtain ⟨α,L⟩:=T.get X
  let f (r:F) (y:ℕ):=wt (m+1) (m+1) r ((y:ℤ)-slot p m x α) (z y-z (slot p m x α))
  have V:U⊆range (p^(m+1)):=by
    intro y Y
    obtain ⟨_,Z,_⟩:=Q y Y
    exact mem_range.mpr Z
  calc
    #U=∑_∈U,1:=by simp
    _ ≤∑y∈U,∑r∈visit p m z A x,f r y:=by
      apply sum_le_sum
      intro y Y
      obtain ⟨r,R⟩:=Q y Y
      have W:r∈visit p m z A x:=mem_filter.mpr ⟨mem_univ _,y,R⟩
      apply le_trans _ (single_le_sum (f:=fun r=>f r y) (fun _ _=>Nat.zero_le _) W)
      obtain ⟨j,J,E,B⟩:=R.2.2 _ L
      unfold f
      rw [wt_exact _ _ J E,ite_eq_left B]
      exact Nat.pow_pos (prime p).pos
    _ ≤∑_∈visit p m z A x,p^m:=by
      rw [sum_comm]
      apply sum_le_sum
      intro r _
      exact (sum_le_sum_of_subset (f:=f r) V).trans
        (top_limit T.good.free (by omega) (slot_lt X α) r)
    _ = _:=by simp

theorem Table.bound (T:Table p m z A B) (X:x<p^m) (C:3≤#(pool p m z A x))
    (Q:∀y∈U,∃r:F,external p m z A x y r):
    #U+#(pool p m z A x)*p^m≤p*p^m:=by
  apply (Nat.add_le_add_right (T.bill X Q) _).trans
  rw [←add_mul,add_comm]
  exact Nat.mul_le_mul_right _ (T.slots X C)

end

end Torus.Pencil.Arbor.Depth.Horizon
