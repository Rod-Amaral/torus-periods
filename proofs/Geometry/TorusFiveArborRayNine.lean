import TorusFiveArborRay729
import TorusFiveArborPivotDet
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

namespace Samples
open Torus.Compression.Pivot.Rows
variable {x y:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {σ₀:Fin (p^a)→Fin (p^k)}

namespace OneLess
open Torus.Compression.Pivot.Rows.Sample

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192


def sample (x:ℕ):ℤ:=
  match x%9 with
  | 0=>0
  | 1=>9
  | 2=>3
  | 3=>54
  | 4=>63
  | 5=>57
  | 6=>12
  | 7=>3
  | _=>6

theorem finite :
    ∀x y l:Fin 9,x≠y → x≠l → y≠l →
    test 9 729 ((y.val:ℤ)-x.val) (3*sample y.val-3*sample x.val)
      ((l.val:ℤ)-x.val) (3*sample l.val-3*sample x.val):=by
  unfold Sample.test
  decide +kernel

theorem divisible (x:ℕ):(3:ℤ)∣sample x:=by
  unfold sample
  split <;>norm_num

theorem compatible :Lip 3 sample:=by
  intro j u v A
  by_cases K:2≤j
  · have H:u%9=v%9:=mod_nat.mp ((pow_dvd_pow _ K).trans A)
    simp [sample,H]
  have J:j=0 ∨ j=1:=by omega
  rcases J with rfl|rfl
  · simp
  rw [pow_one]
  exact dvd_sub (divisible v) (divisible u)

theorem feasible :Feasible 3 2 6 sample:=by
  refine ⟨compatible,?_⟩
  intro i I j J l L ij il jl H
  exact excludes (finite ⟨i,I⟩ ⟨j,J⟩ ⟨l,L⟩ (fun Q=>ij (congrArg Fin.val Q))
    (fun Q=>il (congrArg Fin.val Q)) (fun Q=>jl (congrArg Fin.val Q))) (determinant H)

#print axioms feasible

end OneLess

end Samples

end Majority

end Pivot

end Torus.Compression
