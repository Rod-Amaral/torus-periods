import TorusFiveArborMajorityOffset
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

theorem projected (H:Feasible p (a+k) n z) (V:Lip p w) (S:Short p a D w)
    (Q:∀x<p^a,∃u<p^(a+k),x≡u [MOD p^a] ∧ w x=z u)
    (E:Enough p a k D z w):Feasible p a (a+D) w:=by
  have P (i:Fin (p^a)):∃u:Fin (p^k),w i.val=z (index i u):=by
    obtain ⟨v,R,L,J⟩:=Q _ i.isLt
    obtain ⟨u,T⟩:=covers i v R L
    exact ⟨u,by rwa [T]⟩
  choose σ M using P
  have K:Cap (1*p^(a+k)) (1*p^n) (Function.uncurry (points z :
      Fin (p^a)→Fin (p^k)→Point)):=by simpa only [one_mul] using cap H
  have C:Constant 1 1 (points z : Fin (p^a)→Fin (p^k)→Point):=by
    intro i u v
    simp [Int.modEq_iff_dvd]
  have N:Broad p a k D (points (k:=k) z) (row z σ):=by
    intro i j ij
    have B:=E i.val i.isLt j.val j.isLt (fun T=>ij (Fin.ext T))
    rw [M i,M j] at B
    exact B.trans_le (Nat.add_le_add (offset (σ i) i) (offset (σ j) j))
  have A:Separated p a D (row z σ):=fun _ _ ij=>
    matchGap ((fast ij).mpr (S _ (Fin.isLt _) _ (Fin.isLt _))) M
  have F:=N.project (by simp) K C.invariant A
  simp only [one_mul] at F
  have B (i:Fin (p^a)):(graph p a w i).1≡(row z σ i).1 [ZMOD (p^a:ℕ)]:=by
    rw [Int.natCast_pow]
    exact level i (σ i)
  have Y (i:Fin (p^a)):(graph p a w i).2≡(row z σ i).2 [ZMOD (p^(a+D):ℕ)]:=by
    simp [Rows.graph,row,points,Tree.pt,M]
  refine ⟨V,?_⟩
  intro i hi j hj l hl ij il jl L
  let x:Fin (p^a):=⟨i,hi⟩
  let y:Fin (p^a):=⟨j,hj⟩
  let o:Fin (p^a):=⟨l,hl⟩
  exact F x y o (fun X=>ij (congrArg Fin.val X)) (fun X=>il (congrArg Fin.val X))
    (fun X=>jl (congrArg Fin.val X)) (line_congr (B x) (Y x) (B y) (Y y) (B o) (Y o) L)


theorem select (H:Feasible p (a+k) n z) (S:Short p a D w)
    (Q:∀x<p^a,∃u<p^(a+k),x≡u [MOD p^a] ∧ w x=z u)
    (E:Enough p a k D z w):∃v,Feasible p a (a+D) v ∧ Short p a D v:=by
  let v:=fun x=>w (x%p^a)
  have V (x:ℕ) (I:x<p^a):v x=w x:=by simp [v,Nat.mod_eq_of_lt I]
  have B:Short p a D v:=by
    intro i I j J t T Z
    rw [V _ I,V _ J]
    exact S i I j J t T Z
  refine ⟨v,projected H ?_ B ?_ ?_,B⟩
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
  · intro i I
    rw [V _ I]
    exact Q i I
  intro i I j J N
  rw [V _ I,V _ J]
  exact E i I j J N

#print axioms select

end Samples

end Majority

end Pivot

end Torus.Compression
