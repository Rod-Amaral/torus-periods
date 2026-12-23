import TorusFiveArborPruneSlope
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
open Torus.Compression.Pivot.Majority.Rays.Local
variable {x y o:Fin (p^a)} {u v h₀:ℕ} {c:ℕ→ℕ} {w₀:ℕ→ℤ}

def Enough (p a k:ℕ) (z w:ℕ→ℤ) (c:ℕ→ℕ):Prop:=
  ∀i<p^a,∀j<p^a,i≠j → p^k<count p a k (min (c i) (c j)) z i (w i)+
    count p a k (min (c i) (c j)) z j (w j)

def Obstruction (p a:ℕ) (w:ℕ→ℤ) (c:ℕ→ℕ):Prop:=
  ∀i<p^a,∀j<p^a,∀l<p^a,i≠j → i≠l → j≠l → ∀b:ℕ,b≤c i → b≤c j → b≤c l →
    Line (p^a) (p^(a+(b+1))) (pt p w i) (pt p w j) (pt p w l) →
      ¬Fast p a (b+1) w i j ∧ ¬Fast p a (b+1) w i l

theorem obstruction (H:Feasible p (a+k) n z)
    (Q:∀i<p^a,∃u<p^(a+k),i≡u [MOD p^a] ∧ w i=z u)
    (V:Enough p a k z w c):Obstruction p a w c:=by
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
  intro i X j Y l O ij il jl b I J U L
  let x:Fin (p^a):=⟨i,X⟩
  let y:Fin (p^a):=⟨j,Y⟩
  let o:Fin (p^a):=⟨l,O⟩
  have N {x y:Fin (p^a)} (D:x.val≠y.val) (T:b≤c x.val) (R:b≤c y.val):
      p^k<(copies p a (b+1) (points z x (σ x)) (points z x:Fin (p^k)→Point)).card+
        (copies p a (b+1) (points z y (σ y)) (points z y:Fin (p^k)→Point)).card:=by
    have G:=V _ x.isLt _ y.isLt D
    rw [M x,M y] at G
    have E:=le_min T R
    exact G.trans_le (Nat.add_le_add
      ((Shapes.fewer E _ _).trans (copyCount _ _)) ((Shapes.fewer E _ _).trans (copyCount _ _)))
  have B (i:Fin (p^a)):(Rows.graph p a w i).1≡(row z σ i).1 [ZMOD (p^a:ℕ)]:=by
    rw [Int.natCast_pow]
    exact level i (σ i)
  have A (i:Fin (p^a)):(Rows.graph p a w i).2≡(row z σ i).2 [ZMOD (p^(a+(b+1)):ℕ)]:=by
    simp [Rows.graph,row,points,Tree.pt,M]
  have F:=line_congr (B x) (A x) (B y) (A y) (B o) (A o) L
  have Z:Line 1 1 (row z σ x) (row z σ y) (row z σ o):=by
    exact ⟨0,0,0,0,by simp [Int.modEq_iff_dvd],by simp [Int.modEq_iff_dvd],
      by simp [Int.modEq_iff_dvd],by simp [Int.modEq_iff_dvd]⟩
  have D:¬(p:ℤ)^a∣(row z σ y).1-(row z σ x).1:=by
    intro E
    have G:=((level y (σ y)).sub (level x (σ x))).dvd_iff.mpr E
    exact ij ((mod_nat.mp G).eq_of_lt_of_lt X Y)
  have xy:x≠y:=fun R=>ij (congrArg Fin.val R)
  have xo:x≠o:=fun R=>il (congrArg Fin.val R)
  have yo:y≠o:=fun R=>jl (congrArg Fin.val R)
  have G:=cover (σ:=σ) (by simp) K C xy xo yo Z F D (N ij I J) (N il I U) (N jl J U)
  exact ⟨fun S=>G.1 (matchGap ((fast xy).mpr S) M),fun S=>G.2 (matchGap ((fast xo).mpr S) M)⟩

end Torus.Compression.Repair.Prune
