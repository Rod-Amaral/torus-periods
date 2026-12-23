import TorusFiveArborRayNine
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

theorem low (i:ℕ) (I:i<3):¬DeepAt 3 1 2 1 sample i:=by
  intro T
  have K:¬(3:ℤ)^2∣sample (i+6)-sample i:=by
    interval_cases i <;>decide
  exact K (T i (by norm_num;omega) (Nat.ModEq.refl _) (i+6) (by norm_num;omega)
    1 le_rfl (by simp))

theorem failed :¬Works 3 1 2 3 sample:=by
  rintro ⟨w,e,S⟩
  have Z (i:ℕ) (I:i<3):e i=0:=by
    by_contra K
    exact low i I ((S.deep _ I).lower (by omega))
  have A (i j:ℕ) (I:i<3) (J:j<3) (N:i≠j):Clash 3 1 w e i j:=by
    have B:Exact 3 0 ((j:ℤ)-i):=by
      refine ⟨by simp,?_⟩
      rw [zero_add,pow_one,←Int.modEq_iff_dvd,Int.natCast_modEq_iff]
      exact fun P=>N (P.eq_of_lt_of_lt I J)
    have U:¬Fast 3 1 0 w i j:=fun F=>F 0 (by decide) B (by simp)
    rw [Clash,Z _ I,Z _ J]
    exact ⟨U,U⟩
  exact S.triangles 0 (by decide) 1 (by decide) 2 (by decide)
    (by decide) (by decide) (by decide) (A 0 1 (by decide) (by decide) (by decide))
    (A 1 2 (by decide) (by decide) (by decide)) (A 2 0 (by decide) (by decide) (by decide))

theorem pairs :∀i<3^1,Pair 1 2 sample i:=by
  intro i I
  rw [pow_one] at I
  left
  interval_cases i <;>decide

theorem short :Short 3 1 3 (vote 1 2 sample):=by
  have K:∀i j:Fin 3,i≠j → ¬(3:ℤ)^3∣vote 1 2 sample j.val-vote 1 2 sample i.val:=by
    decide
  intro i I j J t T P
  have A:i≠j:=by
    rintro rfl
    exact P.2 (by simp)
  have : t=0:=by omega
  subst t
  exact K ⟨i,I⟩ ⟨j,J⟩ (fun E=>A (congrArg Fin.val E))

theorem rare :∀i<3^1,¬Pair 1 3 sample i:=by
  intro i I
  rw [pow_one] at I
  interval_cases i <;>unfold Pair <;>decide

theorem strict :
    ∃z,Feasible 3 2 6 z ∧ ¬Works 3 1 2 3 z ∧ (∀i<3^1,Pair 1 2 z i) ∧
      (∀i<3^1,¬Pair 1 3 z i) ∧
      Short 3 1 3 (vote 1 2 z):=⟨sample,feasible,failed,pairs,rare,short⟩

#print axioms strict

end OneLess

end Samples

end Majority

end Pivot

end Torus.Compression
