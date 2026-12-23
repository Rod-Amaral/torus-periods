import TorusFiveArborBranchRayFloodSelect
namespace Torus.Pencil.Arbor.Depth.BranchRay.Flood
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay
variable {C₀ C₁:F}
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Landing (Cover Both affine rep)

def lift (p:ℕ) (z:ℕ→ℤ):ℕ→ℤ:=fun x=>p*z x

theorem inflate (H:Feasible p m n z):Feasible p m (n+1) (lift p z):=by
  constructor
  · intro j x y V
    rw [lift,lift,←mul_sub]
    exact dvd_mul_of_dvd_right (H.lip V) _
  intro x X y Y w W I J K
  rintro ⟨a,b,c,t,Ya,Yb,Wa,Wb⟩
  apply H.free _ X _ Y _ W I J K
  have P:(p:ℤ)≠0:=Int.natCast_ne_zero.mpr (prime p).ne_zero
  have M (x y a b:ℤ) (E:(p:ℤ)*x-p*y≡p*(a*b) [ZMOD (p^(n+1):ℕ)]):
      x-y≡a*b [ZMOD (p^n:ℕ)]:=by
    rw [←mul_sub,pow_succ',Nat.cast_mul] at E
    exact Int.ModEq.mul_left_cancel' P E
  have B (x y a:ℤ) (E:(p:ℤ)*x-p*y≡a*t [ZMOD (p^(n+1):ℕ)]):(p:ℤ)∣a*t:=by
    rw [Int.modEq_iff_dvd,pow_succ',Nat.cast_mul] at E
    rw [←mul_sub] at E
    simpa only [sub_add_cancel] using dvd_add (dvd_of_mul_right_dvd E) (dvd_mul_right (p:ℤ) (x-y))
  by_cases T:(p:ℤ)∣t
  · obtain ⟨s,rfl⟩:=T
    refine ⟨a,b,c,s,Ya,M _ _ _ _ ?_,Wa,M _ _ _ _ ?_⟩
    · rw [mul_left_comm _ a s];exact Yb
    rw [mul_left_comm _ b s];exact Wb
  have D:=Nat.prime_iff_prime_int.mp (prime p)
  obtain ⟨u,rfl⟩:=(D.dvd_mul.mp (B _ _ _ Yb)).resolve_right T
  obtain ⟨v,rfl⟩:=(D.dvd_mul.mp (B _ _ _ Wb)).resolve_right T
  refine ⟨u,v,p*c,t,?_,M _ _ _ _ ?_,?_,M _ _ _ _ ?_⟩
  · rw [mul_left_comm u,←mul_assoc];exact Ya
  · rw [←mul_assoc];exact Yb
  · rw [mul_left_comm v,←mul_assoc];exact Wa
  rw [←mul_assoc];exact Wb

omit [Fact p.Prime] in
theorem lift_tint {g:ℕ→ZMod p} (T:Tint p m d z g):Tint p m (d+1) (lift p z) g:=by
  intro x X y Y
  rw [lift,lift,←mul_sub,pow_succ' _ (d+1),pow_succ' _ d,mul_assoc]
  have V:=T x X y Y
  rw [pow_succ'] at V
  exact V.mul_left'

end Torus.Pencil.Arbor.Depth.BranchRay.Flood
