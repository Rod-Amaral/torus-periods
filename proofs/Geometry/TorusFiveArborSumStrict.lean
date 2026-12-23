import TorusFiveArborSumExample
import TorusFiveArborSumSlots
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

local instance :Fact (Nat.Prime 7):=⟨by decide⟩

def chosen (_:Fin 3):Fin 7:=0

theorem size (i:Fin 3):(copies 7 1 1 (grp i (chosen i)) (grp i)).card=3:=by
  have P:∀i:Fin 3,(univ.filter fun t:Fin 7=>
      (grp i (chosen i)).1≡(grp i t).1 [ZMOD (7:ℤ)^1] ∧
      (grp i (chosen i)).2≡(grp i t).2 [ZMOD (7:ℤ)^(1+1)]).card=3:=by decide +kernel
  have Q: copies 7 1 1 (grp i (chosen i)) (grp i)=univ.filter
      (fun t:Fin 7=>(grp i (chosen i)).1≡(grp i t).1 [ZMOD (7:ℤ)^1] ∧
      (grp i (chosen i)).2≡(grp i t).2 [ZMOD (7:ℤ)^(1+1)]):=by
    ext x
    simp [copies,Copy]
  exact (congrArg Finset.card Q).trans (P i)

theorem sep:Separated 7 1 1 (fun i=>grp i (chosen i)):=by
  have P:∀i j:Fin 3,i≠j → ¬(7:ℤ)^2∣(grp j (chosen j)).2-(grp i (chosen i)).2:=by decide
  exact fun _ _ H=>⟨0,by decide,by simp,P _ _ H⟩

theorem failure (i j:Fin 3):¬Protected 7 1 1 1 grp (fun i=>grp i (chosen i)) i j:=by
  intro L
  obtain ⟨d,U,Q,T⟩:=(pair_iff (by decide:0<1)).mp L
  interval_cases d
  · obtain ⟨t,K,_,N⟩:=Q
    have:∀i j:Fin 3,(7:ℤ)∣(grp j (chosen j)).2-(grp i (chosen i)).2:=by decide
    exact N (by rw [show t=0 by omega];exact this i j)
  rw [size,size] at T
  exact (by decide:¬(7:ℕ)^1<3+3) T

theorem strict: Test 7 1 1 1 grp (fun i=>grp i (chosen i)) ∧
    ¬Criterion 7 1 1 1 grp (fun i=>grp i (chosen i)):=by
  refine ⟨⟨sep,?_,?_⟩,?_⟩
  · have P:∀i j:Fin 3,i≠j → ¬(7:ℤ)∣(grp j (chosen j)).1-(grp i (chosen i)).1:=by decide
    exact fun _ _ _ ij _=>.inr (wide_of_unit (by decide) (P _ _ ij))
  · intro i j l ij _ _
    right;right;right
    refine ⟨1,le_rfl,sep i j ij,?_⟩
    change 7^1+allowance 7 1 < (copies 7 1 1 (grp i (chosen i)) (grp i)).card+
      (copies 7 1 1 (grp j (chosen j)) (grp j)).card+
      (copies 7 1 1 (grp l (chosen l)) (grp l)).card
    rw [size,size,size]
    decide
  intro H
  rcases H.triangles 0 1 2 (by decide) (by decide) (by decide) with L|L|L <;>
    exact failure _ _ L

theorem projected:Cap (1*7^1) (1*7^(1+1)) (fun i=>grp i (chosen i)):=
  strict.1.project (by decide) ok (by intro i u v;simp [Int.modEq_iff_dvd])

#print axioms strict
#print axioms projected

end Seven

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
