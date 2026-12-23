import TorusFiveArborSumApply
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

namespace Seven
open Torus.Compression.Pivot.Rows.Sample
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

def row (x:Fin 3) (y:Fin 7):ℕ:=x.val+(if y.val<3 then 0 else 3)

def grp (x:Fin 3) (y:Fin 7):Point:=
  let u:=row x y
  (↑(u+7*y.val:ℕ),↑(7*(u^2%7)+49*u+2401*y.val^2:ℕ))

def vec (x:Fin 3×Fin 7):Point:=grp x.1 x.2

theorem finite :∀a b c:Fin 3×Fin 7,a≠b → a≠c → b≠c →
    test 49 16807 ((vec b).1-(vec a).1) ((vec b).2-(vec a).2)
      ((vec c).1-(vec a).1) ((vec c).2-(vec a).2):=by
  simp only [Prod.forall]
  unfold Rows.Sample.test
  decide +kernel

theorem ok :Cap (1*7^(1+1)) (1*7^5) (Function.uncurry grp):=by
  intro i j l ij il jl H
  exact excludes (finite i j l ij il jl) (determinant H)

#print axioms ok

end Seven

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
