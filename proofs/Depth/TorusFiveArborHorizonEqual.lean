import TorusFiveArborHorizonArc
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

theorem Sharp.product (T:Sharp P v₁) (V:Shows P W v₁) (L:#W<#P) (I:i∈P)
    (J:l∈P) (N:l≠i):
    ∏x∈(P.erase i).erase l,(x-i)=∏x∈(P.erase i).erase l,(x-l):=by
  let R:=(P.erase i).erase l
  let s:=slope v₁ i l
  have K₁:∏x∈R,(slope v₁ i x-s)=∏y∈W.erase s,(y-s):=by
    rw [show W.erase s=R.image (slope v₁ i) from (T.puncture V L I J N).symm,
      prod_image (show Set.InjOn (slope v₁ i) ↑R from
        fun _ X _ Y=>T i I (mem_erase.mp X).2 (mem_erase.mp Y).2)]
  have K₂:∏x∈R,(slope v₁ l x-s)=∏y∈W.erase s,(y-s):=by
    have H:R.image (slope v₁ l)=W.erase s:=by
      unfold R s
      rw [erase_right_comm,T.puncture V L J I N.symm,symmetry v₁ N]
    rw [←H,prod_image (show Set.InjOn (slope v₁ l) ↑R from
      fun _ X _ Y=>T l J (mem_erase.mpr ⟨(mem_erase.mp X).1,(mem_erase.mp (mem_erase.mp X).2).2⟩)
        (mem_erase.mpr ⟨(mem_erase.mp Y).1,(mem_erase.mp (mem_erase.mp Y).2).2⟩))]
  have Z:∏y∈W.erase s,(y-s)≠0:=
    prod_ne_zero_iff.mpr (fun _ Y=>sub_ne_zero.mpr (mem_erase.mp Y).1)
  have E:∏x∈R,((x-i)*(slope v₁ i x-s))=∏x∈R,((x-l)*(slope v₁ l x-s)):=by
    apply prod_congr rfl
    intro x X
    exact determinant v₁ N (mem_erase.mp (mem_erase.mp X).2).1 (mem_erase.mp X).1
  rw [prod_mul_distrib,prod_mul_distrib,K₁,K₂] at E
  exact mul_right_cancel₀ Z E

def prodAt (P:Finset (ZMod p)) (i:ZMod p):ZMod p:=∏x∈P.erase i,(x-i)

theorem Sharp.sign (T:Sharp P v₁) (V:Shows P W v₁) (L:#W<#P) (I:i∈P)
    (J:l∈P) (N:l≠i):
    prodAt P i= -prodAt P l:=by
  unfold prodAt
  rw [←mul_prod_erase _ _ (mem_erase.mpr ⟨N,J⟩),
    ←mul_prod_erase (P.erase l) _ (mem_erase.mpr ⟨N.symm,I⟩),
    T.product V L I J N,erase_right_comm]
  ring

end Torus.Pencil.Arbor.Depth.Horizon
