import TorusFiveArborLastCommon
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

def branch (f:ℕ→ZMod p→ZMod p) (i:ZMod p) (x:ℕ):ZMod p→ZMod p:=f (put i x)
def marked (m:ℕ) (f:ℕ→ZMod p→ZMod p) (i:ZMod p):Prop :=
  ∃x<p^m,Missing (m+1) 0 f (put i x)
def live (m:ℕ) (f:ℕ→ZMod p→ZMod p) :Prop:=∃x<p^m,Active (f x)
def excludes (m:ℕ) (f:ℕ→ZMod p→ZMod p) (ξ:ZMod p):Prop:=
  ∀x<p^m,∀α,f x α≠ξ

omit [Fact p.Prime] in
theorem Shift.put_same (Q:Shift p j x y ξ) (α:ZMod p):
    Shift p (j+1) (put α x) (put α y) ξ:=by
  obtain ⟨u,E,F⟩:=Q
  refine ⟨u,?_,F⟩
  simp only [put,Nat.cast_add,Nat.cast_mul,pow_succ]
  linear_combination (p:ℤ)*E

theorem Shift.put_diff (α β:ZMod p) (x y:ℕ):Shift p 0 (put α x) (put β y) (β-α):=by
  exact ⟨(put β y:ℤ)-put α x,by simp,by simp [put_cast]⟩

theorem inside (X:x<p^m) (U:¬marked m f ξ) (B:Blocked (m+1) f (put ξ x)):
    Blocked m (branch f ξ) x:=by
  obtain ⟨j,J,V⟩:=B
  cases j with
  | zero=>exact (U ⟨x,X,V⟩).elim
  | succ j=>
    obtain ⟨α,r,R,A⟩:=V
    exact ⟨j,by omega,α,r,R,fun y Y u T D=>A _ (put_lt ξ Y) u T (D.put_same ξ)⟩

theorem marked.line (A:marked m f ξ):
    ∃a r:ZMod p, r≠0 ∧ ¬excludes m (branch f ξ) a ∧
      ∀η:ZMod p,η≠ξ → excludes m (branch f η) (a+r*(η-ξ)):=by
  obtain ⟨x,X,α,r,R,W⟩:=A
  exact ⟨f (put ξ x) α,r,R,fun U=>U _ X α rfl,fun η N y Y=>
    W _ (put_lt η Y) _ (sub_ne_zero.mpr N) (Shift.put_diff ξ η x y)⟩

end Last

end Torus.Chain.Canopy
