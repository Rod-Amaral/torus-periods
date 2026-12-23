import TorusFiveArborOffsetShape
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

theorem conflict (H:Feasible p (a+k) n z) (S:Short p a (d+1) w) (V:Lip p w)
    (M:∀i:Fin (p^a),w i.val=z (index i (σ₀ i))) (ij:x≠y) (il:x≠l₁) (jl:y≠l₁)
    (P:Line (p^a) (p^(a+(d+1))) (graph p a w x) (graph p a w y) (graph p a w l₁))
    (Q:Tie p (graph p a w x) (graph p a w y) (graph p a w l₁)):
    ∃b h g,Pattern p a k d z w x.val y.val l₁.val b h g:=by
  obtain ⟨b,h,g,B,G,X,Y,L⟩:=shaped S V ij jl P Q
  refine ⟨b,h,g,B,G,X,Y,L,?_⟩
  have K:Cap (1*p^(a+k)) (1*p^n) (Function.uncurry (points z :
      Fin (p^a)→Fin (p^k)→Point)):=by simpa only [one_mul] using cap H
  have C:Constant 1 1 (points z : Fin (p^a)→Fin (p^k)→Point):=by
    intro i u v
    simp [Int.modEq_iff_dvd]
  have F (i:Fin (p^a)):(graph p a w i).1≡(Rows.row z σ₀ i).1 [ZMOD (p^a:ℕ)]:=by
    rw [Int.natCast_pow]
    exact level i (σ₀ i)
  have T (i:Fin (p^a)):(graph p a w i).2=(Rows.row z σ₀ i).2:=by
    simp only [Rows.graph,Rows.row,points,Tree.pt,M]
  have A:Partner p a (g+1) (Rows.row z σ₀ x) (Rows.row z σ₀ y) (Rows.row z σ₀ l₁):=by
    constructor
    · simpa only [Tie,First,T] using Q
    exact line_congr (F x) (by rw [T x]) (F y) (by rw [T y])
      (F l₁) (by rw [T l₁]) (lowerLine P (by omega))
  have J:Line 1 1 (Rows.row z σ₀ x) (Rows.row z σ₀ y) (Rows.row z σ₀ l₁):=
    ⟨0,0,0,0,by simp [Int.modEq_iff_dvd],by simp [Int.modEq_iff_dvd],
      by simp [Int.modEq_iff_dvd],by simp [Int.modEq_iff_dvd]⟩
  have R:Exact p (b+g+1) ((Rows.row z σ₀ y).2-(Rows.row z σ₀ x).2):=by
    rw [←T,←T]
    exact X.2
  have E:Exact p (b+g+1+h) ((Rows.row z σ₀ l₁).2-(Rows.row z σ₀ y).2):=by
    rw [←T,←T,show b+g+1+h=b+h+g+1 by omega]
    exact L.2
  have U:=unequal (by simp) K C (matchGap (X.gap (by omega)) M)
    ij il jl J A (matchGap (L.gap B) M) R E
  rw [M x,M y,M l₁]
  exact U.less (units_le.mpr ((copyCount _ _).trans (units_le.mp le_rfl)))
    (copyCount _ _) (copyCount _ _)

#print axioms conflict

end Shapes

end Local

end Rays

end Majority

end Pivot

end Torus.Compression
