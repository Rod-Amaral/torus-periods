import TorusFiveArborOffsetFacts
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

namespace Local
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {σ₀:Fin (p^a)→Fin (p^k)}

namespace Shapes
open Torus.Compression.Sums Fan.Offset
variable {x₀ y₀ l₀:ℕ} {l₁:Fin (p^a)}

omit [Fact p.Prime] in
theorem multiple {P:ℕ→Prop} [DecidablePred P]
    (H:∀u v:ℕ,P (v+u*b) ↔ P v):
    ((univ:Finset (Fin (p*b))).filter (fun t=>P t.val)).card=
      p*((univ:Finset (Fin b)).filter (fun v=>P v.val)).card:=by
  rw [card_filter,card_filter,←Equiv.sum_comp finProdFinEquiv,←univ_product_univ,sum_product]
  have C (u:Fin p) (v:Fin b):P (finProdFinEquiv (u,v)).val ↔ P v.val:=by
    simp [finProdFinEquiv]
    rw [mul_comm b,H]
  simp_rw [C]
  simp

omit [Fact p.Prime] in
theorem counted (L:Lip p z) (D:d≤k) (x:ℕ) (u:ℤ):
    count p a (k+1) d z x u=p*count p a k d z x u:=by
  rw [count,pow_succ',count]
  apply multiple (P:=fun i=>z (x+p^a*i)≡u [ZMOD (p:ℤ)^(a+d)])
  intro i j
  have K:(x+p^a*(j+i*p^k):ℕ)≡x+p^a*j [MOD p^(a+d)]:=by
    apply Nat.ModEq.of_dvd (pow_dvd_pow _ (show a+d≤a+k by omega))
    rw [mul_add,←add_assoc,mul_left_comm _ i,←pow_add]
    simp
  have T:=Int.modEq_iff_dvd.mpr (L (mod_nat.mpr K))
  exact ⟨fun Q=>T.symm.trans Q,fun Q=>T.trans Q⟩

#print axioms counted

end Shapes

end Local

end Rays

end Majority

end Pivot

end Torus.Compression
