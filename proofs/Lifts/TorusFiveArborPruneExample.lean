import TorusFiveArborPruneBlock
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
open Torus.Compression.Pivot.Majority.Rays.Local
variable {x y o:Fin (p^a)} {u v h₀:ℕ} {c:ℕ→ℕ} {w₀:ℕ→ℤ}

namespace Example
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


theorem pair :∀i<3,Pair 1 2 sample i:=by
  intro i I
  left
  interval_cases i <;>decide

theorem not_all:¬Column.Stretch.Common 3 1 2 sample:=by
  intro H
  exact (by decide:¬(3:ℤ)^3∣sample 8-sample 2) (H 2 (by decide) 8 (by decide) (by decide))

theorem fails (M:∀i<3,∃u<9,i≡u [MOD 3] ∧ w i=sample u):¬Short 3 1 3 w:=by
  intro S
  obtain ⟨x,I,P,Q⟩:=M 0 (by decide)
  obtain ⟨y,J,U,V⟩:=M 1 (by decide)
  have A:∀x:Fin 9,0≡x.val [MOD 3] → (3:ℤ)^3∣sample x.val:=by decide
  have B:∀x:Fin 9,1≡x.val [MOD 3] → (3:ℤ)^3∣sample x.val:=by decide
  have K:Exact 3 0 ((↑(1:ℕ):ℤ)-↑(0:ℕ)):=by decide
  apply S 0 (by decide) 1 (by decide) 0 (by decide) K
  rw [V,Q]
  exact dvd_sub (B ⟨y,J⟩ U) (A ⟨x,I⟩ P)

abbrev picks:=vote 1 2 sample

theorem ready (i:ℕ) (I:i<2):Fast 3 1 2 picks i 2 ∧ Fast 3 1 3 picks i 2:=by
  constructor <;>intro j J _ <;>rw [show j=0 by omega] <;>interval_cases i <;>decide

theorem path:Leaf 3 1 2 picks 0 1 1:=by
  refine ⟨⟨0,by decide,by decide,by decide,rfl⟩,?_⟩
  intro l L A B
  rw [show l=2 by norm_num at L;omega]
  exact (ready 0 (by decide)).1

theorem flexible:Flexible 3 1 2 picks:=by
  intro i X j Y I N
  norm_num at X Y
  by_cases L:j=2
  · subst j
    exact (N (ready i (by omega)).2).elim
  by_cases K:i=2
  · subst i
    exact (N (ready j (by omega)).2.symm).elim
  rcases (show i=0 ∧ j=1 ∨ i=1 ∧ j=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨_,path⟩
  exact .inr ⟨_,path⟩

theorem passes:Feasible 3 2 6 sample ∧ ¬Column.Stretch.Common 3 1 2 sample ∧
    (∀w:ℕ→ℤ,(∀i<3,∃u<9,i≡u [MOD 3] ∧ w i=sample u) → ¬Short 3 1 3 w) ∧
    (∀i<3,Pair 1 2 sample i) ∧ Flexible 3 1 2 picks ∧ Block 3 1 4:=
  ⟨feasible,not_all,fun _=>fails,pair,flexible,ternary feasible pair flexible⟩

end Example

end Torus.Compression.Repair.Prune
