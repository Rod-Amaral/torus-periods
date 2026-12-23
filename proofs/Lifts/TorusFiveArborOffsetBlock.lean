import TorusFiveArborOffsetConflict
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

theorem project (H:Feasible p (a+k) n z) (S:Short p a (d+1) w) (V:Lip p w)
    (Q:∀x<p^a,∃u<p^(a+k),x≡u [MOD p^a] ∧ w x=z u) (R:¬Witness p a k d z w):
    Feasible p a (a+(d+1)) w:=by
  have P (i:Fin (p^a)):∃u:Fin (p^k),w i.val=z (index i u):=by
    obtain ⟨v,R,L,J⟩:=Q _ i.isLt
    obtain ⟨u,T⟩:=covers i v R L
    exact ⟨u,by rwa [T]⟩
  choose σ M using P
  refine ⟨V,?_⟩
  intro i hi j hj l hl ij il jl L
  let x:Fin (p^a):=⟨i,hi⟩
  let y:Fin (p^a):=⟨j,hj⟩
  let o:Fin (p^a):=⟨l,hl⟩
  have B:x≠y:=fun X=>ij (congrArg Fin.val X)
  have C:x≠o:=fun X=>il (congrArg Fin.val X)
  have D:y≠o:=fun X=>jl (congrArg Fin.val X)
  have P:Line (p^a) (p^(a+(d+1))) (graph p a w x) (graph p a w y) (graph p a w o):=L
  apply R
  rcases tied p (graph p a w x) (graph p a w y) (graph p a w o) with T|T|T
  · exact ⟨i,hi,j,hj,l,hl,conflict H S V M B C D P T⟩
  · exact ⟨j,hj,l,hl,i,hi,conflict H S V M D B.symm C.symm (rotateLine P) T⟩
  exact ⟨l,hl,i,hi,j,hj,conflict H S V M C.symm D.symm B (rotateLine (rotateLine P)) T⟩

theorem block (H:Feasible p (a+k) n z) (S:Short p a (d+1) w)
    (Q:∀x<p^a,∃u<p^(a+k),x≡u [MOD p^a] ∧ w x=z u) (R:¬Witness p a k d z w):
    Block p a (a+(d+1)):=by
  let v:=fun x=>w (x%p^a)
  have V (x:ℕ) (I:x<p^a):v x=w x:=by simp [v,Nat.mod_eq_of_lt I]
  have B:Short p a (d+1) v:=by
    intro i I j J t U Z
    rw [V _ I,V _ J]
    exact S i I j J t U Z
  refine ⟨d,by omega,v,project H B ?_ ?_ ?_,B⟩
  · intro j i u L
    by_cases J:a≤j
    · have R:i%p^a=u%p^a:=mod_nat.mp ((pow_dvd_pow _ J).trans L)
      simp [v,R]
    have M (x:ℕ):∃y:ℕ,(x:ℤ)≡y [ZMOD (p:ℤ)^j] ∧ v x=z y:=by
      obtain ⟨y,_,R,T⟩:=Q _ (Nat.mod_lt x (Nat.pow_pos (prime p).pos))
      refine ⟨y,?_,T⟩
      apply Int.ModEq.of_dvd (pow_dvd_pow _ (show j≤a by omega))
      rw [←Int.natCast_pow,Int.natCast_modEq_iff]
      exact (Nat.mod_modEq _ _).symm.trans R
    obtain ⟨x,X,I⟩:=M i
    obtain ⟨y,Y,U⟩:=M u
    rw [I,U]
    exact H.lip ((Y.sub X).dvd_iff.mp L)

  · intro x X
    rw [V x X]
    exact Q x X
  rintro ⟨x,X,y,Y,l,L,b,h,g,T⟩
  apply R
  refine ⟨x,X,y,Y,l,L,b,h,g,?_⟩
  simpa only [Pattern,Order,V x X,V y Y,V l L] using T

#print axioms block

end Shapes

end Local

end Rays

end Majority

end Pivot

end Torus.Compression
