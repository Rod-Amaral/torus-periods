import TorusFiveArborPruneExample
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

/-- A triple is already clear at the precision shared by its three members. -/
def Stable (p a:ℕ) (w:ℕ→ℤ) (c:ℕ→ℕ):Prop:=
  ∀i<p^a,∀j<p^a,∀l<p^a,i≠j → i≠l → j≠l →
    ¬Line (p^a) (p^(a+(min (c i) (min (c j) (c l))+1))) (pt p w i) (pt p w j) (pt p w l)

def Triangles (p a:ℕ) (w:ℕ→ℤ) (c:ℕ→ℕ):Prop:=
  ∀i<p^a,∀j<p^a,∀l<p^a,i≠j → i≠l → j≠l →
    let b:=min (c i) (min (c j) (c l))
    Fast p a (b+1) w i j ∨ Fast p a (b+1) w i l ∨ Fast p a (b+1) w j l

omit [Fact p.Prime] in
theorem Obstruction.stable (E:Obstruction p a w c) (S:Triangles p a w c):Stable p a w c:=by
  intro i X j Y l T I J K L
  let b:=min (c i) (min (c j) (c l))
  have A:b≤c i:=min_le_left _ _
  have B:b≤c j:=(min_le_right _ _).trans (min_le_left _ _)
  have C:b≤c l:=(min_le_right _ _).trans (min_le_right _ _)
  have R:=E _ X _ Y _ T I J K b A B C L
  have U:=E _ Y _ T _ X K I.symm J.symm b B C A (rotateLine L)
  rcases S _ X _ Y _ T I J K with V|V|V
  · exact R.1 V
  · exact R.2 V
  exact U.1 V

omit [Fact p.Prime] in
theorem Stable.clear (S:Stable p a w c) (P:Preserve p a w w₀ c)
    (B:∀i<p^a,c i≤d) (V:Lip p w₀):Feasible p a (a+(d+1)) w₀:=by
  refine ⟨V,?_⟩
  intro i X j Y l T I J K L
  let b:=min (c i) (min (c j) (c l))
  have A:b≤c i:=min_le_left _ _
  have D:b≤c j:=(min_le_right _ _).trans (min_le_left _ _)
  have E:b≤c l:=(min_le_right _ _).trans (min_le_right _ _)
  have Q:=lowerLine L (Nat.succ_le_succ (A.trans (B _ X)))
  have C (i:ℕ):(pt p w₀ i).1≡(pt p w i).1 [ZMOD (p^a:ℕ)]:=Int.ModEq.refl _
  exact S _ X _ Y _ T I J K (line_congr (C i) (preserve_pt P X A)
    (C j) (preserve_pt P Y D) (C l) (preserve_pt P T E) Q)

def Near (p a:ℕ) (w:ℕ→ℤ) (c:ℕ→ℕ) (i j:ℕ):Prop:=
  w i≡w j [ZMOD (p:ℤ)^(a+min (c i) (c j))]

omit [Fact p.Prime] in
theorem Near.symm (E:Near p a w c u v):Near p a w c v u:=by
  unfold Near
  rw [min_comm]
  exact Int.ModEq.symm E

omit [Fact p.Prime] in
theorem Stable.matching (S:Stable p a w c) (X:u<p^a) (Y:v<p^a) (T:t<p^a)
    (I:u≠v) (J:u≠t) (M:Near p a w c u v) (N:Near p a w c u t):v=t:=by
  by_contra K
  let b:=min (c u) (min (c v) (c t))
  have B (j:ℕ) (U:b≤min (c u) (c j)) (P:Near p a w c u j):
      (pt p w j).2-(pt p w u).2≡0 [ZMOD (p^(a+(b+1)):ℕ)]:=by
    rw [Int.modEq_zero_iff_dvd,Int.natCast_pow,←Nat.add_assoc,pow_succ']
    change (p:ℤ)*p^(a+b)∣p*w j-p*w u
    rw [←mul_sub]
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ (Nat.add_le_add_left U a)).trans
      (Int.modEq_iff_dvd.mp P))
  apply S _ X _ Y _ T I J K
  refine ⟨(v:ℤ)-u,(t:ℤ)-u,1,0,by simp [Tree.pt],?_,by simp [Tree.pt],?_⟩
  · rw [mul_zero]
    exact B v (by unfold b;omega) M
  rw [mul_zero]
  exact B t (by unfold b;omega) N

end Torus.Compression.Repair.Prune
