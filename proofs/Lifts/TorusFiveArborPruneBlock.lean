import TorusFiveArborPruneChoose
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
theorem Enough.of_uniform (B:∀i<p^a,c i≤d)
    (M:∀i<p^a,∀j<p^a,i≠j → p^k<count p a k d z i (w i)+count p a k d z j (w j)):
    Enough p a k z w c:=by
  intro i X j Y I
  have E:=(min_le_left (c i) (c j)).trans (B i X)
  exact (M i X j Y I).trans_le (Nat.add_le_add (Shapes.fewer E _ _) (Shapes.fewer E _ _))

theorem Flexible.block (F:Flexible p a d w) (H:Feasible p (a+k) n z)
    (Q:∀i<p^a,∃u<p^(a+k),i≡u [MOD p^a] ∧ w i=z u)
    (V:∀i<p^a,∀j<p^a,i≠j → p^k<count p a k d z i (w i)+count p a k d z j (w j)):
    Block p a (a+(d+1)):=F.plan.block H Q (Enough.of_uniform F.plan.bound V)

omit [Fact p.Prime] in
theorem automatic (S:Short p a (d+1) w):Flexible p a d w:=
  fun _ X _ Y _ N=>(N (S _ X _ Y)).elim

theorem ternary (H:Feasible 3 (a+1) n z) (P:∀i<3^a,Pair a d z i)
    (F:Flexible 3 a d (vote a d z)):Block 3 a (a+(d+1)):=by
  apply F.block H (vote_chosen _ _)
  intro x X y Y _
  exact lt_of_lt_of_le (by decide:3^1<2+2)
    (Nat.add_le_add (vote_support (P _ X)) (vote_support (P _ Y)))

theorem ternary_iff (A:0<a):
    (∃z,Feasible 3 (a+1) (a+(d+1)+2) z ∧
      (∀i<3^a,Pair a d z i) ∧ Flexible 3 a d (vote a d z)) ↔ Block 3 a (a+(d+1)):=by
  constructor
  · rintro ⟨_,H,P,F⟩
    exact ternary H P F
  intro B
  obtain ⟨z,H,P,S⟩:=(oneEarlier (d:=d) A).mpr B
  exact ⟨z,H,P,automatic S⟩

theorem at729 (H:Feasible 3 6 14 z) (P:∀i<243,Pair 5 6 z i)
    (F:Flexible 3 5 6 (vote 5 6 z)):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨_,V,_,T⟩:=(block_iff (d:=6)).mp (ternary H P F)
  exact shorter729 V T

theorem iff729 :
    (∃z,Feasible 3 6 14 z ∧ (∀i<243,Pair 5 6 z i) ∧ Flexible 3 5 6 (vote 5 6 z)) ↔
      ∃z,Feasible 3 5 12 z ∧ ∃s:ZMod 3,∀x<243,load 5 6 s z x=0:=
  (ternary_iff (d:=6) (a:=5) (by decide)).trans (block_iff (d:=6))

end Torus.Compression.Repair.Prune
