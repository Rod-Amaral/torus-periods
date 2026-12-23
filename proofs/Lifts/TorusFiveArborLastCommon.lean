import TorusFiveArborLastCost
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

theorem shift_exists (J:j<m) (x:ℕ) (ξ:ZMod p):∃y<p^m,Shift p j x y ξ:=by
  let v:=x+p^j*ξ.val
  refine ⟨v%p^m,Nat.mod_lt _ (Nat.pow_pos (prime p).pos),?_⟩
  have K:(v%p^m:ℕ)+(p^m)*(v/p^m)=x+p^j*ξ.val:=Nat.mod_add_div v (p^m)
  obtain ⟨w,W⟩:=pow_dvd_pow (p:ℤ) J
  have L:=congrArg (fun u:ℕ=>(u:ℤ)) K
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,W,pow_succ] at L
  refine ⟨ξ.val-(p:ℤ)*w*↑(v/p^m),?_,by simp⟩
  linear_combination L

def Shared (m:ℕ) (f:ℕ→ZMod p→ZMod p) (ξ:ZMod p):Prop :=
  ∀x<p^m,∃α:ZMod p,f x α=ξ

theorem Missing.owns (B:Missing m j f x) (J:j<m) (E:Shared m f ξ):
    ∃α:ZMod p, f x α=ξ ∧ ∀η:ZMod p,Shared m f η → η=ξ:=by
  obtain ⟨α,r,R,A⟩:=B
  have W (u:ZMod p) (U:Shared m f u):u=f x α:=by
    by_contra N
    let s:ZMod p:=(u-f x α)/r
    have V:s≠0:=div_ne_zero (sub_ne_zero.mpr N) R
    obtain ⟨y,Y,D⟩:=shift_exists J x s
    obtain ⟨β,L⟩:=U y Y
    exact A y Y s V D β (by rw [L,show r*s=u-f x α from mul_div_cancel₀ _ R];ring)
  exact ⟨α,(W _ E).symm,fun η T=>(W η T).trans (W _ E).symm⟩

theorem common (O:2<p) (H:Feasible p (m+1) (m+1+(c+m)+1) z)
    (K:Together p m z (range (p^(m+1)))) (U:Shared m (paint p m z) ξ)
    (V:Shared m (paint p m z) η) (N:η≠ξ):
    p+(m+1)*(p-1)<4*p^(c+3):=by
  rw [←mul_one 4]
  apply cost O H K (Subset.refl (range (p^m))) _ (by simp)
  rintro x _ ⟨j,J,B⟩
  obtain ⟨_,_,T⟩:=B.owns J U
  exact N (T _ V)

end Last

end Torus.Chain.Canopy
