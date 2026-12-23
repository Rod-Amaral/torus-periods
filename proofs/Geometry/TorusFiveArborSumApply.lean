import TorusFiveArborSumLocal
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

theorem Enough.project (ha:0<a) (H:Feasible p (a+k) n z) (V:Lip p w) (W:Enough p a k d z w):
    Feasible p a (a+(d+1)) w:=by
  have Q:=W.get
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

  have N:Fan.Test p a k (d+1) (points (k:=k) z) (row z σ):=by
    refine ⟨fun _ _ ij=>matchGap ((fast ij).mpr (W.short _ (Fin.isLt _) _ (Fin.isLt _))) M,?_,?_⟩
    · intro i j l ij T
      apply Or.inr
      apply wide_of_unit ha
      intro L
      have J: index i (σ i)≡index j (σ j) [MOD p]:=by
        rw [←Int.natCast_modEq_iff,Int.modEq_iff_dvd]
        exact L
      apply T
      apply Safe.good M ij
      apply W.edge _ i.isLt _ j.isLt (fun A=>ij (Fin.ext A))
      exact ((same i (σ i)).of_dvd (dvd_pow_self _ ha.ne')).trans
        (J.trans ((same j (σ j)).symm.of_dvd (dvd_pow_self _ ha.ne')))
    intro i j l ij il jl
    exact (W.tri _ i.isLt _ j.isLt _ l.isLt (fun K=>ij (Fin.ext K)) (fun K=>il (Fin.ext K))
      (fun K=>jl (Fin.ext K))).imp (Safe.good M ij)
        (Or.imp (Safe.good M jl) (Or.imp (Safe.good M il.symm) (Plenty.good M ij)))
  have F:=N.project (by simp) K C
  simp only [one_mul] at F
  have B (i:Fin (p^a)):(graph p a w i).1≡(row z σ i).1 [ZMOD (p^a:ℕ)]:=by
    rw [Int.natCast_pow]
    exact level i (σ i)
  have Y (i:Fin (p^a)):(graph p a w i).2≡(row z σ i).2 [ZMOD (p^(a+(d+1)):ℕ)]:=by
    simp [Rows.graph,row,points,Tree.pt,M]
  refine ⟨V,?_⟩
  intro i hi j hj l hl ij il jl L
  let x:Fin (p^a):=⟨i,hi⟩
  let y:Fin (p^a):=⟨j,hj⟩
  let o:Fin (p^a):=⟨l,hl⟩
  exact F x y o (fun X=>ij (congrArg Fin.val X)) (fun X=>il (congrArg Fin.val X))
    (fun X=>jl (congrArg Fin.val X)) (line_congr (B x) (Y x) (B y) (Y y) (B o) (Y o) L)



theorem Enough.block (ha:0<a) (H:Feasible p (a+k) n z) (W:Enough p a k d z w):
    Block p a (a+(d+1)):=by
  let v:=fun x=>w (x%p^a)
  have V (x:ℕ) (I:x<p^a):v x=w x:=by simp [v,Nat.mod_eq_of_lt I]
  have Q:=W.get
  have T {x y:ℕ} (X:x<p^a) (Y:y<p^a) (M:Safe p a k d z w x y):Safe p a k d z v x y:=by
    unfold Safe Fast
    rw [V _ X,V _ Y]
    exact M
  have B:Enough p a k d z v:=by
    refine ⟨?_,?_,fun _ I _ J ij E=>T I J (W.edge _ I _ J ij E),?_⟩
    · intro i I j J t U Z
      rw [V _ I,V _ J]
      exact W.short i I j J t U Z
    · intro i I
      rw [V _ I]
      exact Q i I
    intro i I j J l L ij il jl
    have A:Plenty p a k d z w i j l → Plenty p a k d z v i j l:=by
      unfold Plenty Fast
      rw [V _ I,V _ J,V _ L]
      exact id
    exact (W.tri _ I _ J _ L ij il jl).imp (T I J) (Or.imp (T J L) (Or.imp (T L I) A))
  refine ⟨d,by omega,v,B.project ha H ?_,B.short⟩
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

#print axioms Enough.project
#print axioms Enough.block

end Local

end Rays

end Majority

end Pivot

end Torus.Compression
