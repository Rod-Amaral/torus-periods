import TorusFiveArborPrunePoll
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
theorem Stable.change (S:Stable p a w c) (P:Preserve p a w w₀ c):Stable p a w₀ c:=by
  intro i X j Y l T I J K L
  let b:=min (c i) (min (c j) (c l))
  have A:b≤c i:=min_le_left _ _
  have B:b≤c j:=(min_le_right _ _).trans (min_le_left _ _)
  have D:b≤c l:=(min_le_right _ _).trans (min_le_right _ _)
  have C (i:ℕ):(pt p w₀ i).1≡(pt p w i).1 [ZMOD (p^a:ℕ)]:=Int.ModEq.refl _
  exact S _ X _ Y _ T I J K (line_congr (C i) (preserve_pt P X A)
    (C j) (preserve_pt P Y B) (C l) (preserve_pt P T D) L)

omit [Fact p.Prime] in
theorem Reach.change (R:Reach p a d w c) (P:Preserve p a w w₀ c):Reach p a d w₀ c:=by
  intro i X j Y e E T D
  by_contra G
  have B:=(P i X).of_dvd (pow_dvd_pow _ (by omega:e+(d+1)≤a+c i))
  have C:=(P j Y).of_dvd (pow_dvd_pow _ (by omega:e+(d+1)≤a+c j))
  exact G (R i X j Y e E T ((C.sub B).dvd_iff.mp D))

def Popular (p a k:ℕ) (z w:ℕ→ℤ) (c:ℕ→ℕ):Prop:=
  ∀i<p^a,Votes p a k (c i) z i (w i)

omit [Fact p.Prime] in
theorem Popular.lower {c':ℕ→ℕ} (V:Popular p a k z w c) (B:∀i<p^a,c' i≤c i):
    Popular p a k z w c':=fun _ X=>(V _ X).lower (B _ X)

omit [Fact p.Prime] in
theorem Popular.change (V:Popular p a k z w c) (P:Preserve p a w w₀ c):
    Popular p a k z w₀ c:=fun _ X=>(V _ X).change (P _ X)

theorem Popular.preserves (V:Popular p a k z w c) (B:∀i<p^a,c i≤d):
    Preserve p a w (poll p a k d z) c:=by
  intro i X
  exact (result X).2 _ (B _ X) _ (V _ X)

def Auto (p a k d:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  let w:=poll p a k d z
  Pass p a d w ∧ Popular p a k z w (demand p a d w)

def Works (p a k d:ℕ) (z w:ℕ→ℤ) (c:ℕ→ℕ):Prop:=
  (∀i<p^a,c i≤d) ∧ Popular p a k z w c ∧ Stable p a w c ∧ Reach p a d w c

theorem automatic_iff:Auto p a k d z ↔ ∃w c,Works p a k d z w c:=by
  constructor
  · rintro ⟨⟨B,R⟩,V⟩
    exact ⟨_,_,B,V,demand_stable B,R⟩
  rintro ⟨w,c,B,V,S,R⟩
  have P:=V.preserves B
  have T:=S.change P
  have M (i:ℕ) (X:i<p^a):demand p a d (poll p a k d z) i≤c i:=
    demand_le (stable_iff.mp T i X)
  exact ⟨⟨fun _ X=>(M _ X).trans (B _ X),(R.change P).lower M⟩,(V.change P).lower M⟩

noncomputable def repaired (p a k d:ℕ) [Fact p.Prime] (z:ℕ→ℤ):ℕ→ℤ:=
  let w:=poll p a k d z
  adjust p a w (demand p a d w)

theorem Auto.build (A:Auto p a k d z) (H:Lip p z):
    Feasible p a (a+(d+1)) (repaired p a k d z) ∧ Short p a (d+1) (repaired p a k d z):=by
  obtain ⟨⟨B,R⟩,_⟩:=A
  exact (demand_stable B).repair (k:=k) B H (fun _ X=>(result X).1) R

theorem Auto.block (A:Auto p a k d z) (H:Lip p z):Block p a (a+(d+1)):=
  ⟨d,rfl,_,A.build H⟩

end Torus.Compression.Repair.Prune
