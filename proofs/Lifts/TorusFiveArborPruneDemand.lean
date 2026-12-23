import TorusFiveArborPruneExact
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

/-- The extra digits needed to exclude every triple through one point. -/
def LocalClear (p a:ℕ) (w:ℕ→ℤ) (i b:ℕ):Prop:=
  ∀j<p^a,∀l<p^a,i≠j → i≠l → j≠l →
    ¬Line (p^a) (p^(a+(b+1))) (pt p w i) (pt p w j) (pt p w l)

omit [Fact p.Prime] in
theorem LocalClear.more (H:LocalClear p a w u b) (U:b≤d):LocalClear p a w u d:=
  fun _ X _ Y I J K L=>H _ X _ Y I J K (lowerLine L (Nat.succ_le_succ U))

omit [Fact p.Prime] in
theorem stable_iff:Stable p a w c ↔ ∀i<p^a,LocalClear p a w i (c i):=by
  constructor
  · intro S i X j Y l T I J K L
    exact S i X j Y l T I J K (lowerLine L (Nat.succ_le_succ (min_le_left _ _)))
  intro H i X j Y l T I J K L
  let b:=min (c i) (min (c j) (c l))
  rcases (show c i≤b ∨ c j≤b ∨ c l≤b by unfold b;omega) with A|A|A
  · exact (H i X).more A _ Y _ T I J K L
  · exact (H j Y).more A _ T _ X K I.symm J.symm (rotateLine L)
  exact (H l T).more A _ X _ Y J.symm K.symm I (rotateLine (rotateLine L))

omit [Fact p.Prime] in
theorem stop (p a d:ℕ) (w:ℕ→ℤ) (i:ℕ):
    ∃b:ℕ,b=d+1 ∨ LocalClear p a w i b:=⟨d+1,.inl rfl⟩

noncomputable def demand (p a d:ℕ) (w:ℕ→ℤ) (i:ℕ):ℕ:=
  Nat.find (stop p a d w i)

omit [Fact p.Prime] in
theorem demand_le (L:LocalClear p a w u b):demand p a d w u≤b:=
  Nat.find_min' (stop _ _ _ _ _) (.inr L)

omit [Fact p.Prime] in
theorem demand_clear (B:demand p a d w u≤d):LocalClear p a w u (demand p a d w u):=by
  have E:demand p a d w u=d+1 ∨ LocalClear p a w u (demand p a d w u):=
    Nat.find_spec (stop p a d w u)
  exact E.resolve_left (by omega)

omit [Fact p.Prime] in
theorem demand_stable (B:∀i<p^a,demand p a d w i≤d):
    Stable p a w (demand p a d w):=
  stable_iff.mpr (fun _ X=>demand_clear (B _ X))

omit [Fact p.Prime] in
theorem Reach.lower {c':ℕ→ℕ} (R:Reach p a d w c)
    (B:∀i<p^a,c' i≤c i):Reach p a d w c':=by
  intro i X j Y e E T D
  exact le_trans (Nat.add_le_add_left (min_le_min (B _ X) (B _ Y)) _)
    (R _ X _ Y _ E T D)

omit [Fact p.Prime] in
theorem Enough.lower {c':ℕ→ℕ} (V:Enough p a k z w c)
    (B:∀i<p^a,c' i≤c i):Enough p a k z w c':=by
  intro i X j Y I
  have M:=min_le_min (B _ X) (B _ Y)
  exact (V _ X _ Y I).trans_le (Nat.add_le_add (Shapes.fewer M _ _) (Shapes.fewer M _ _))

def Pass (p a d:ℕ) (w:ℕ→ℤ):Prop:=
  (∀i<p^a,demand p a d w i≤d) ∧ Reach p a d w (demand p a d w)

omit [Fact p.Prime] in
theorem pass_iff:Pass p a d w ↔
    ∃c:ℕ→ℕ,(∀i<p^a,c i≤d) ∧ Stable p a w c ∧ Reach p a d w c:=by
  constructor
  · rintro ⟨B,R⟩
    exact ⟨_,B,demand_stable B,R⟩
  rintro ⟨c,B,S,R⟩
  have M (i:ℕ) (X:i<p^a):demand p a d w i≤c i:=demand_le (stable_iff.mp S _ X)
  exact ⟨fun _ X=>(M _ X).trans (B _ X),R.lower M⟩

end Torus.Compression.Repair.Prune
