import TorusFiveArborPruneAuto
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

omit [Fact p.Prime] in
theorem Popular.enough (V:Popular p a k z w c):Enough p a k z w c:=by
  intro i X j Y _
  have P:=(V _ X).lower (min_le_left (c i) (c j))
  have Q:=(V _ Y).lower (min_le_right (c i) (c j))
  unfold Votes at P Q
  omega

omit [Fact p.Prime] in
theorem Sparse.triangles (S:Sparse p a w c):Triangles p a w c:=by
  intro i X j Y l T I J K
  dsimp only
  rcases (show c i≤c j ∧ c i≤c l ∨ c j≤c i ∧ c j≤c l ∨ c l≤c i ∧ c l≤c j by omega)
    with ⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  · rw [min_eq_left (le_min A B)]
    exact (S _ X _ Y _ T I J K A B).imp id Or.inl
  · rw [min_eq_left B,min_eq_right A]
    exact (S _ Y _ X _ T I.symm K J A B).imp (fun H=>H.symm) Or.inr
  rw [min_eq_right B,min_eq_right A]
  exact .inr ((S _ T _ X _ Y J.symm K.symm I A B).imp (fun H=>H.symm) (fun H=>H.symm))

theorem Plan.auto (P:Plan p a d w c)
    (H:Feasible p (a+k) n z)
    (Q:∀i<p^a,∃u<p^(a+k),i≡u [MOD p^a] ∧ w i=z u)
    (V:Popular p a k z w c):Auto p a k d z:=
  automatic_iff.mpr ⟨w,c,P.bound,V,(obstruction H Q V.enough).stable P.sparse.triangles,
    necessary (preserves _ _ _ _ _) P.short⟩

theorem ternary_auto (H:Feasible 3 (a+1) n z) (P:∀i<3^a,Pair a d z i)
    (F:Flexible 3 a d (vote a d z)):Auto 3 a 1 d z:=by
  have B:Popular 3 a 1 z (vote a d z) (fun _=>d):=by
    intro i X
    exact lt_of_lt_of_le (by decide:3^1<2*2) (Nat.mul_le_mul_left 2 (vote_support (P _ X)))
  exact F.plan.auto H (vote_chosen _ _) (B.lower F.plan.bound)

theorem at729_auto (H:Lip 3 z) (A:Auto 3 5 1 6 z):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨_,V,_,T⟩:=(block_iff (d:=6)).mp (A.block H)
  exact shorter729 V T

theorem auto_block (A:0<a):
    (∃z,Feasible 3 (a+1) (a+(d+1)+2) z ∧ Auto 3 a 1 d z) ↔ Block 3 a (a+(d+1)):=by
  constructor
  · rintro ⟨_,H,B⟩
    exact B.block H.lip
  intro B
  obtain ⟨z,H,P,F⟩:=(ternary_iff (d:=d) A).mpr B
  exact ⟨z,H,ternary_auto H P F⟩

theorem auto729 :
    (∃z,Feasible 3 6 14 z ∧ Auto 3 5 1 6 z) ↔
      ∃z,Feasible 3 5 12 z ∧ ∃s:ZMod 3,∀x<243,load 5 6 s z x=0:=
  (auto_block (a:=5) (d:=6) (by decide)).trans (block_iff (d:=6))

theorem Example.automatic:Auto 3 1 1 2 Example.sample:=
  ternary_auto Example.feasible Example.pair Example.flexible

end Torus.Compression.Repair.Prune
