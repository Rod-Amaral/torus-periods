import TorusFiveArborBranchRayTileMoment
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tile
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
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}

variable {v₂:F→F→ℕ}

def trace (z:ℕ→ℤ) (i:F) (v:F→F→ℕ) (h:F):ℤ:=
  ∑u:F,child z i (v h u)

theorem tilted (z:ℕ→ℤ) (i:F) (v:F→F→ℕ) (h r:F):
    trace z i v h=∑u:F,child z i (v h (u+r*h)):=by
  exact (Equiv.sum_comp (Equiv.addRight (r*h)) (fun k=>child z i (v h k))).symm

theorem moment (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (D:Rows (Matrix.next z i) a₁ a₂ E₀)
    (J:Function.Injective (fun j:F=>a₂ j-r*j))
    (W:∀j u:F,At (Matrix.next z i) j u (v₂ j u)) (h:F):
    Int.ModEq 243 (trace z i v₂ h-trace z i v₂ 0) (81*(r.val:ℤ)*h.val):=by
  choose p Q T _ using fun u:F=>start G R E (W 0 u).lt
  have P (u v:F) (N:u≠v):¬(3:ℤ)^2∣(p v:ℤ)-p u:=
    distinct_diag G (W 0 u).lt (W 0 v).lt ((W 0 u).index.trans (W 0 v).index.symm)
      (by rw [(W 0 u).color,(W 0 v).color];exact N) (T u) (T v)
  have S:=slope_sum Q P
  rw [tilted z i v₂ h r,trace,←sum_sub_distrib]
  let L:=pivot E₀ h-pivot E₀ 0
  apply Int.ModEq.trans (b:=∑u:F,27*(p u:ℤ)*L)
  · apply sum_mod
    exact fun u=>connect G R E D J W (T u) h
  rw [←sum_mul,←mul_sum]
  have F₁:Int.ModEq 243 (27*(∑u:F,(p u:ℤ))*L) (27*(3*r.val)*L):=
    (Int.ModEq.mul_left' S (c:=27)).mul_right L
  apply F₁.trans
  rw [show (27:ℤ)*(3*r.val)=81*r.val by ring,Int.modEq_iff_dvd,←mul_sub,
    show (243:ℤ)=81*↑(3:ℕ) by decide,mul_assoc]
  apply mul_dvd_mul_left
  apply dvd_mul_of_dvd_right
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  simp [L,pivot_mod]
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
