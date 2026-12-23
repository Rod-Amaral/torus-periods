import TorusFiveArborMeanTrial
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Mean
open scoped Pointwise
variable {A₀ B₀ C₀:Finset (ZMod p)} {q u₁ v₁ t₁:ZMod p} {i₁ j₁:ℕ}

open Torus.Decomposition
variable {F G:ℕ→ZMod p} {C₁ C₂ C₃:ZMod p}

namespace Example
open Torus.Compression.Pivot.Rows.Sample
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 5000

def sample (x:ℕ):ℤ:=
  match x%9 with
  | 0=>0
  | 1=>2916
  | 2=>1458
  | 3=>4374
  | 4=>237
  | 5=>9
  | 6=>384
  | 7=>117
  | _=>723

theorem check :
    ∀x y l:Fin 9,x≠y → x≠l → y≠l →
    test 9 19683 ((y.val:ℤ)-x.val) (3*sample y.val-3*sample x.val)
      ((l.val:ℤ)-x.val) (3*sample l.val-3*sample x.val):=by
  unfold Torus.Compression.Pivot.Rows.Sample.test
  decide +kernel

theorem divisible (x:ℕ):(3:ℤ)∣sample x:=by
  unfold sample
  split <;>norm_num

theorem lip :Lip 3 sample:=by
  intro j u v A
  by_cases K:2≤j
  · have H:u%9=v%9:=mod_nat.mp ((pow_dvd_pow _ K).trans A)
    simp [sample,H]
  have J:j=0 ∨ j=1:=by omega
  rcases J with rfl|rfl
  · simp
  rw [pow_one]
  exact dvd_sub (divisible v) (divisible u)

theorem valid :Feasible 3 2 9 sample:=by
  refine ⟨lip,?_⟩
  intro i I j J l L ij il jl H
  exact excludes (check ⟨i,I⟩ ⟨j,J⟩ ⟨l,L⟩ (fun Q=>ij (congrArg Fin.val Q))
    (fun Q=>il (congrArg Fin.val Q)) (fun Q=>jl (congrArg Fin.val Q))) (determinant H)


theorem separate:Short 3 2 7 sample:=by
  intro i X j Y e E G
  have B:∀x y:Fin 9,∀b:Fin 2,(3:ℤ)^b.val∣(y.val:ℤ)-x.val →
      ¬(3:ℤ)^(b.val+1)∣(y.val:ℤ)-x.val → ¬(3:ℤ)^(b.val+7)∣sample y.val-sample x.val:=by
    decide +kernel
  exact B ⟨_,X⟩ ⟨_,Y⟩ ⟨_,E⟩ G.1 G.2

theorem lower:Low 3 1 6 root sample:=by
  intro i X
  have B:∀x:Fin 9,sample x.val≡root x.val [ZMOD (3:ℤ)^7]:=by decide
  exact B ⟨_,X⟩

theorem solvable:Solve 3 1 6 root:=demands (by decide) lower valid

theorem repaired:Possible 3 1 6 root:=⟨_,lower,valid,separate⟩


end Example

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
