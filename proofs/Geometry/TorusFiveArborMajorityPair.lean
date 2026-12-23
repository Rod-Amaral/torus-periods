import TorusFiveArborMajorityMeet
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

/-- Horizontal lifts retaining a specified number of height digits. -/
noncomputable def slots (p a k D:ℕ) [Fact p.Prime] (B:Point) (q:κ→Point):Finset (ZMod (p^k)):=
  univ.filter (fun t=>∃v,(q v).1≡B.1+(p:ℤ)^a*t.val [ZMOD (p:ℤ)^(a+k)] ∧
    (q v).2≡B.2 [ZMOD (p:ℤ)^(a+k+D)])

theorem liftPair (G:Gap p a D A B) (F:First p A B C) (I:First p A C B)
    (L:Line (p^a) (p^(a+D)) A B C) (q₁ q₂:κ→Point)
    (H:p^k<(slots p a k D B q₁).card+(slots p a k D C q₂).card) (n:ℕ):
    ∃v w,Line (p^(a+k)) (p^n) A (q₁ v) (q₂ w):=by
  obtain ⟨W,N,P,Q⟩:=matchAt G F I L (Nat.le_add_right a k)
  obtain ⟨s,S,t,T₀,X⟩:=affine N H P
  obtain ⟨v,B₁,B₂⟩:=(mem_filter.mp S).2
  obtain ⟨w,C₁,C₂⟩:=(mem_filter.mp T₀).2
  have K:(q₁ v).1≡B.1 [ZMOD (p:ℤ)^a]:=by
    apply (B₁.of_dvd (pow_dvd_pow _ (Nat.le_add_right a k))).trans
    simp
  have M:=G.change K.symm (B₂.symm.of_dvd
    (pow_dvd_pow _ (show a+D≤a+k+D by omega)))
  refine ⟨v,w,finish (W:=W) M (Nat.le_add_right a k) ?_ ?_ n⟩
  · apply (C₁.sub_right A.1).trans
    apply Int.ModEq.trans _ ((B₁.symm.sub_right A.1).mul_left W)
    rw [add_sub_right_comm,add_sub_right_comm B.1]
    exact X
  exact (C₂.sub_right _).trans (Q.trans ((B₂.symm.sub_right _).mul_left W))

#print axioms liftPair

end Majority

end Pivot

end Torus.Compression
