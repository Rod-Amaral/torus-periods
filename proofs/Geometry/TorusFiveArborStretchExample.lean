import TorusFiveArborStretchBlock
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Column
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {ρ:Fin (p^a)→Fin (p^k)} {φ:Fin (p^a)→ZMod p}

namespace Stretch
open Torus.Pencil.Arbor.Depth.Orders
variable {x₀ y₀ v₁:ℕ}

namespace Test
open Torus.Compression.Pivot.Rows.Sample

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192


def sample (x:ℕ):ℤ:=
  match x%9 with
  | 0=>0
  | 1=>0
  | 2=>3
  | 3=>27
  | 4=>54
  | 5=>30
  | 6=>27
  | 7=>54
  | _=>30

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


theorem fixed :Common 3 1 2 sample:=by
  have K:∀x:Fin 3,∀y:Fin 9,x.val≡y.val [MOD 3] → (3:ℤ)^3∣sample y.val-sample x.val:=by
    decide
  intro i I j J T
  exact K ⟨i,I⟩ ⟨j,J⟩ T

theorem changed :∀i<3,¬FixedClass 3 1 4 sample i:=by
  intro i I V
  have N:¬(3:ℤ)^4∣sample (i+3)-sample i:=by interval_cases i <;>decide
  exact N (V (i+3) (by norm_num;omega) (by simp))

theorem fails (M:∀i<3,∃u<9,i≡u [MOD 3] ∧ w i=sample u):¬Short 3 1 3 w:=by
  intro S
  obtain ⟨x,I,P,Q⟩:=M 0 (by decide)
  obtain ⟨y,J,U,V⟩:=M 1 (by decide)
  have A:=(fixed 0 (by decide)) _ I P
  have B:=(fixed 1 (by decide)) _ J U
  have K:Exact 3 0 ((↑(1:ℕ):ℤ)-↑(0:ℕ)):=by decide
  apply S 0 (by decide) 1 (by decide) 0 (by decide) K
  rw [V,Q]
  have C:sample 0=0:=by decide
  have D:sample 1=0:=by decide
  rw [C,sub_zero] at A
  rw [D,sub_zero] at B
  exact dvd_sub B A

theorem strict :
    Feasible 3 2 6 sample ∧ Common 3 1 2 sample ∧ (∀i<3,¬FixedClass 3 1 4 sample i) ∧
    (∀w:ℕ→ℤ,(∀i<3,∃u<9,i≡u [MOD 3] ∧ w i=sample u) → ¬Short 3 1 3 w) ∧
    Feasible 3 1 4 (repaired 3 1 1 sample) ∧ Short 3 1 3 (repaired 3 1 1 sample):=by
  have A:Apart 3 1 2 sample:=by intro i I j J t T;omega
  exact ⟨feasible,fixed,changed,fun _=>fails,correct (a:=1) (e:=1)
    (by decide) (by decide) feasible fixed A (few (a:=1) (d:=2) (by decide) feasible fixed)⟩

#print axioms strict

end Test

end Stretch

end Column

end Repair

end Torus.Compression
