import TorusFiveArborWordExact
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Build
variable {x y z:ℤ×ℕ} {a₁ a₂ a₃:ℕ} {v₁ v₂:ℤ}

/-- The maximum size of each of three equally large classes for k+1 digits. -/
def equalMax (p k:ℕ):ℕ:=
  if p%3=2 then (p+1)/3*p^k else p^(k+1)/3

theorem over (k:ℕ):oversize p (k+1) (equalMax p k+1):=by
  by_cases R:p%3=2
  · rw [equalMax,ite_eq_left R]
    exact raisedScale R _
  rw [equalMax,ite_eq_right R]
  by_cases T:p%3=1
  · exact thirdScale T _
  have P:3∣p:=Nat.dvd_of_mod_eq_zero (by omega)
  have E:p=3:=((Fact.out:p.Prime).eq_one_or_self_of_dvd 3 P).resolve_left (by decide)
    |>.symm
  subst p
  rw [pow_succ,Nat.mul_div_cancel _ (by decide:0<3)]
  exact thirds _

theorem holds (T:0<t) (H:t≤equalMax p k):Rounded p (k+1) t t t:=by
  unfold equalMax at H
  split at H
  · refine ⟨k,by omega,?_⟩
    rw [show k+1-k=1 by omega,pow_one]
    have K:(t-1)/p^k<(p+1)/3:=(Nat.div_lt_iff_lt_mul
      (pow_pos (Fact.out:p.Prime).pos _)).mpr (by omega)
    omega
  refine ⟨0,by omega,?_⟩
  rw [Nat.sub_zero,pow_zero,Nat.div_one]
  omega

theorem equal (hp:2<p) (T:0<t):
    Admits p (k+1) t t t ↔ t≤equalMax p k:=by
  rw [exact_sizes hp T T T]
  exact ⟨fun R=>le_of_not_gt (fun U=>(over k).excludes U U U R),holds T⟩

theorem three_cases :
    Admits 3 2 3 3 3 ∧ ¬Admits 3 2 4 4 4 ∧
    Admits 3 2 6 3 3 ∧ ¬Admits 3 2 5 4 3:=by
  rw [equal (by decide) (by decide),equal (by decide) (by decide),
    exact_sizes (by decide) (by decide) (by decide) (by decide),
    exact_sizes (by decide) (by decide) (by decide) (by decide)]
  refine ⟨by decide,by decide,⟨1,by decide,by decide⟩,?_⟩
  rintro ⟨d,D,W⟩
  interval_cases d <;>norm_num at W

#print axioms equal
#print axioms three_cases

end Build

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
