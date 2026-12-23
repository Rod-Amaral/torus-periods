import TorusFiveArborFringeMain
import TorusFiveArborBarrierRate
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Fringe
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w D K c : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h A B C : F} {f:ℕ → F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Chain.Divide Torus.Chain.Canopy.Jump Torus.Chain.Canopy.Energy
variable {U:Finset ℕ}


theorem enough (X:2324523004≤m) (H:Feasible 3 m (2*m+2) z)
    (P:Prefix 3 m t z):t+1+4≤m:=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  have V:=(Torus.Chain.Canopy.Last.Three.Digit.prefix_bound H P).2
  by_contra! L
  have K:3^(3*(m+2-t)+4)≤3^19:=Nat.pow_le_pow_right (by decide) (by omega)
  norm_num only [Nat.reducePow] at K
  omega

theorem either_way (X:2324523004≤m) (H:Feasible 3 m (2*m+2) z)
    (P:Prefix 3 m t z) (R:U⊆range (3^t)) (V:∀u∈U,splitAt 3 m t z u):
    9*U.card≤5*3^t ∨
      ∃a:ℕ,m=a+t+2 ∧ 2324522933≤a+1:=by
  have A:=enough X H P
  by_cases L:t<71
  · exact .inr ⟨m-t-2,by omega,by omega⟩
  left
  obtain ⟨a,E⟩:=Nat.exists_eq_add_of_le (show t+2≤m by omega)
  rw [show m=t+1+(a+1) by omega] at H P V
  have J:=three_share H (by omega) P R V
  have K:=Nat.mul_le_mul_right U.card (show 147≤2*t+5 by omega)
  omega

theorem all_levels (X:2324523004≤m) (H:Feasible 3 m (2*m+2) z)
    (P:Prefix 3 m t z):
    9*#((range (3^t)).filter (splitAt 3 m t z))≤7*3^t:=by
  rcases either_way X H P (filter_subset (splitAt 3 m t z) (range (3^t)))
    (fun _ L=>(mem_filter.mp L).2) with K|⟨a,rfl,J⟩
  · omega
  exact seven_ninths J H P

theorem all_binary (X:2324523004≤m) (H:Feasible 3 m (2*m+2) z)
    (T:Tint 3 m t z f) (N:∀x<3^m,f x≠C):
    9*#((range (3^t)).filter (splitAt 3 m t z))≤5*3^t:=by
  have P:Prefix 3 m t z:=by
    intro x U y V
    have L:=(T _ U _ V).of_dvd (pow_dvd_pow (↑(3:ℕ):ℤ) (Nat.le_succ t))
    exact L.dvd_iff.mpr (dvd_mul_right _ _)
  rcases either_way X H P (filter_subset (splitAt 3 m t z) (range (3^t)))
    (fun _ L=>(mem_filter.mp L).2) with K|⟨a,rfl,J⟩
  · exact K
  exact fewer (long_suffix J) (by omega) H T N (filter_subset _ _) (fun _ L=>(mem_filter.mp L).2)

end Torus.Pencil.Arbor.Depth.Fringe
