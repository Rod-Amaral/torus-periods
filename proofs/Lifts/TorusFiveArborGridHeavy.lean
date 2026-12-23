import TorusFiveArborGridLimits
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

namespace Grid
variable {Y:ℕ→ZMod 3} {D E R S₁ T₁ W:ZMod 3}

theorem slot_mod (P:0<m) (x:ℕ) (α:ZMod 3):(slot 3 m x α:ZMod 3)=x:=by
  rw [slot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,show ((3:ℕ):ZMod 3)=0 by decide,
    zero_pow P.ne',zero_mul,add_zero]

theorem Board.large (H:Board m z) (P:0<m) (D:hole m (color m z) I A) (N:B≠A):
    3^m<(cell m (color m z) I B).card:=by
  obtain ⟨x,X,α,β,W⟩:=H.changes I
  have U:=slot_lt X α
  have V:=slot_lt X β
  have Q:=D.cover (D _ U) (D _ V) W
  rw [pow_succ'] at Q
  have T:∀a b c d:ZMod 3,¬(b≠a ∧ c≠a ∧ b≠c ∧ d≠a ∧ d≠b ∧ d≠c):=by decide
  by_cases Y:B=color m z (put I (slot 3 m x α))
  · have R:=H.less (A:=color m z (put I (slot 3 m x β)))
      (mem_filter.mpr ⟨mem_range.mpr V,rfl⟩) U W (by rw [slot_mod P,slot_mod P])
    rw [Y];omega
  have Z:B=color m z (put I (slot 3 m x β)):=Classical.byContradiction
    fun G=>T _ _ _ _ ⟨D _ U,D _ V,W,N,Y,G⟩
  have R:=H.less (A:=color m z (put I (slot 3 m x α)))
    (mem_filter.mpr ⟨mem_range.mpr U,rfl⟩) V W.symm (by rw [slot_mod P,slot_mod P])
  rw [Z];omega

theorem Board.heavy (H:Board m z) (P:0<m):
    ∃a r:ZMod 3,∀i:ZMod 3,3^m<(cell m (color m z) i (a+r*i)).card:=by
  obtain ⟨a,A⟩:=H.omits 0
  obtain ⟨b,B⟩:=H.omits 1
  obtain ⟨c,C⟩:=H.omits 2
  have T:∀x b c:ZMod 3,∃r:ZMod 3,x+r*1≠b ∧ x+r*2≠c:=by decide
  obtain ⟨r,R,S⟩:=T (a+1) b c
  refine ⟨a+1,r,?_⟩
  intro i
  have E:∀j:ZMod 3,j=0 ∨ j=1 ∨ j=2:=by decide
  rcases E i with rfl|rfl|rfl
  · exact H.large P A (by simp)
  · exact H.large P B R
  · exact H.large P C S

end Grid

end Three

end Last

end Torus.Chain.Canopy
