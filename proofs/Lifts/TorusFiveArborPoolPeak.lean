import TorusFiveArborPoolActualBound
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SectionLine
variable {F:ι→Point} {x y u v:ℤ}

namespace Lift
open Torus.Chain Torus.Compression.Pivot Torus.Compression.Pivot.Majority.Rays.Fan
variable {F₀ G:ι→ℤ} {I:Finset ι} {U₀ V₀ W₀:ℤ} {x₀ y₀ z₀:ℕ}

open Offset.Pool.Full.Threshold

def peak (p k:ℕ):ℕ:=2*p^k+2-boundary p k

theorem SharpCap.raise {n₁:ℕ} (H:SharpCap p k a d n s) (Q:n≤n₁):
    SharpCap p k a d n₁ s:=by
  obtain ⟨E,F,M,X,Y,O,R,T,S⟩:=H
  refine ⟨E,F,M,X,Y,?_,R,T,S⟩
  intro i j l ij il jl L
  obtain ⟨t,u,v,w,D,J,B,G⟩:=L
  have K:(↑(p^n:ℕ):ℤ)∣↑(p^n₁:ℕ):=by
    rw [Int.natCast_dvd_natCast]
    exact pow_dvd_pow _ Q
  exact O i j l ij il jl ⟨t,u,v,w,D,J.of_dvd K,B,G.of_dvd K⟩

theorem maximum (K:2≤k) (A:k≤a) (D:a+heightIndex p k+d≤n):
    IsGreatest {s:ℕ | SharpCap p k a d n s} (peak p k):=by
  have T:=twice (p:=p) K
  have E:peak p k+boundary p k=2*p^k+2:=by unfold peak;omega
  refine ⟨(sharp_cap K A E d).raise D,fun _ V=>?_⟩
  have:=cutoff K (by omega:0<a) V
  omega

#print axioms maximum

end Lift

end SectionLine

end Torus.Compression
