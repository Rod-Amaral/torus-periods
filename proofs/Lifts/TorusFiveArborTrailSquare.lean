import TorusFiveArborTrailFrame
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

open Torus.Chain.Canopy (Pairs pairing)
variable {f:ι→Point} {M N:ℕ} {S:Finset ι}


theorem Clear.sub (C:Clear p m F G E) (L:S⊆E):Clear p m F G S:=
  fun _ I _ J _ K=>C _ (L I) _ (L J) _ (L K)

theorem Clear.matching (C:Clear p m F G E) (P:p.Prime) (B:p^m<b+bill p m b)
    (L:2*k+b≤E.card+1) : Pairs (Direction p m F G) E k := by
  apply pairing _ _ L
  · rintro u ⟨j,_,T,_⟩
    exact T.2 (by simp)
  intro S V R
  by_contra! A
  have K:=(C.sub V).toll P (follow A) R
  omega

theorem Clear.proportion (C:Clear p m F G E) (P:p.Prime) (H:h≤m)
    (B:p*(p^m+p^h)<(p+h*(p-1))*(b+1))
    (L:2*k+b≤E.card+1) : Pairs (Direction p m F G) E k := by
  apply pairing _ _ L
  · rintro u ⟨j,_,T,_⟩
    exact T.2 (by simp)
  intro S V R
  by_contra! A
  have K:=(C.sub V).density P (follow A) H
  exact B.not_ge ((Nat.mul_le_mul_left _ R).trans K)

theorem slanted (p m:ℕ) (f:ι→Point) (E:Finset ι) (s:ℤ) :
    Seen (p^m) (p^m) p m f E (fun i=>(f i).2-s*(f i).1) (fun i=>(f i).1) := by
  refine ⟨(0,0),(0,1),(1,s),by simp,by simp,?_⟩
  intro i _
  simp [mul_comm s]

theorem vertical (p m:ℕ) (f:ι→Point) (E:Finset ι) :
    Seen (p^m) (p^m) p m f E (fun i=>(f i).1) (fun i=>(f i).2) := by
  refine ⟨(0,0),(1,0),(0,1),by simp,by simp,?_⟩
  intro i _
  simp

theorem square (P:p.Prime) (C:Cap (p^m) (p^m) f) (s:ℤ) (B:p^m<b+bill p m b)
    (L:2*k+b≤E.card+1) :
    Pairs (Direction p m (fun i=>(f i).2-s*(f i).1) (fun i=>(f i).1)) E k ∧
    Pairs (Direction p m (fun i=>(f i).1) (fun i=>(f i).2)) E k :=
  ⟨((slanted p m f E s).clear C).matching P B L,((vertical p m f E).clear C).matching P B L⟩

end Torus.Compression.Pivot.Majority.Rays.Fan
