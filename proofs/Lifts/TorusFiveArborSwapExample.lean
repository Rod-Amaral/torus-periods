import TorusFiveArborSwapStuck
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

namespace Initial

open Torus.Compression.Pivot.Rows.Sample

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192


def sample (x:ℕ):ℤ:=
  match x%9 with
  | 0=>0
  | 1=>9
  | 2=>72
  | 3=>0
  | 4=>3
  | 5=>39
  | 6=>78
  | 7=>57
  | _=>39

theorem finite :
    ∀x y l:Fin 9,x≠y → x≠l → y≠l →
    test 9 243 ((y.val:ℤ)-x.val) (3*sample y.val-3*sample x.val)
      ((l.val:ℤ)-x.val) (3*sample l.val-3*sample x.val):=by
  unfold Torus.Compression.Pivot.Rows.Sample.test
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

theorem feasible :Feasible 3 2 5 sample:=by
  refine ⟨compatible,?_⟩
  intro i I j J l L ij il jl H
  exact excludes (finite ⟨i,I⟩ ⟨j,J⟩ ⟨l,L⟩ (fun Q=>ij (congrArg Fin.val Q))
    (fun Q=>il (congrArg Fin.val Q)) (fun Q=>jl (congrArg Fin.val Q))) (determinant H)



theorem occupied (q:ZMod 3):∃x<9,0<load 2 2 q sample x:=by
  by_contra! R
  have B:Short 3 2 3 (translate 3 2 q sample):=by
    apply (short_iff _).mpr
    intro x X
    rw [shear_load]
    exact Nat.eq_zero_of_le_zero (R x X)
  have K:q=0 ∨ q=1 ∨ q=2:=(by decide:∀r:ZMod 3,r=0 ∨ r=1 ∨ r=2) q
  rcases K with rfl|rfl|rfl
  · exact B 0 (by decide) 3 (by decide) 1 (by decide) (by decide) (by decide)
  · exact B 0 (by decide) 1 (by decide) 0 (by decide) (by decide) (by decide)
  exact B 4 (by decide) 7 (by decide) 1 (by decide) (by decide) (by decide)

theorem no_stable:¬Pass 3 2 2 sample:=by
  intro E
  obtain ⟨c,_,K,R⟩:=pass_iff.mp E
  have H:Line (3^2) (3^(2+(1+1))) (pt 3 sample 0) (pt 3 sample 3) (pt 3 sample 1):=
    ⟨3,1,1,27,by decide,by decide,by decide,by decide⟩
  have G:=need_three K (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) H
  have M:=R 0 (by decide) 3 (by decide) 1 (by decide) (by decide) (by decide)
  omega

end Initial

namespace Final

open Torus.Compression.Pivot.Rows.Sample

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192


def sample (x:ℕ):ℤ:=
  match x%9 with
  | 0=> -27
  | 1=>9
  | 2=>72
  | 3=>27
  | 4=>3
  | 5=>12
  | 6=>78
  | 7=>57
  | _=>66

theorem finite :
    ∀x y l:Fin 9,x≠y → x≠l → y≠l →
    test 9 243 ((y.val:ℤ)-x.val) (3*sample y.val-3*sample x.val)
      ((l.val:ℤ)-x.val) (3*sample l.val-3*sample x.val):=by
  unfold Torus.Compression.Pivot.Rows.Sample.test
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

theorem feasible :Feasible 3 2 5 sample:=by
  refine ⟨compatible,?_⟩
  intro i I j J l L ij il jl H
  exact excludes (finite ⟨i,I⟩ ⟨j,J⟩ ⟨l,L⟩ (fun Q=>ij (congrArg Fin.val Q))
    (fun Q=>il (congrArg Fin.val Q)) (fun Q=>jl (congrArg Fin.val Q))) (determinant H)



theorem unchanged:Low 3 1 2 Initial.sample sample:=by
  intro x X
  have U:∀i:Fin 9,sample i.val≡Initial.sample i.val [ZMOD (3:ℤ)^3]:=by decide
  exact U ⟨x,X⟩

theorem short:Short 3 2 3 sample:=by
  have U:∀i j:Fin 9,∀e:Fin 2,Exact 3 e.val ((j.val:ℤ)-i.val) →
      ¬(3:ℤ)^(e.val+3)∣sample j.val-sample i.val:=by
    unfold Exact
    decide +kernel
  exact fun i X j Y e E=>U ⟨i,X⟩ ⟨j,Y⟩ ⟨e,E⟩

theorem works:Possible 3 1 2 Initial.sample:=⟨sample,unchanged,feasible,short⟩

theorem strict:Feasible 3 2 5 Initial.sample ∧ ¬Pass 3 2 2 Initial.sample ∧
    (∀q:ZMod 3,∃x<9,0<load 2 2 q Initial.sample x) ∧ Frees 3 1 2 Initial.sample 0 ∧
    Small 3 1 2 Initial.sample ∧ Single 3 1 2 Initial.sample:=by
  have L:Frees 3 1 2 Initial.sample 0:=by
    rw [frees_iff,show translate 3 2 0 Initial.sample=Initial.sample by funext i;simp [translate]]
    exact works
  exact ⟨Initial.feasible,Initial.no_stable,Initial.occupied,L,(signal works).2.1,works.single⟩

end Final

end Switch

end Torus.Compression.Repair.Prune
