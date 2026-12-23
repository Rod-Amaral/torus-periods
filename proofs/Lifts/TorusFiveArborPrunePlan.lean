import TorusFiveArborPruneFree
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

def Late (p a d:ℕ) (w:ℕ→ℤ) (i j b:ℕ):Prop:=
  ∃e<a,Exact p e ((j:ℤ)-i) ∧ (p:ℤ)^(e+(d+1))∣w j-w i ∧ a+b=e+d

structure Plan (p a d:ℕ) (w:ℕ→ℤ) (c:ℕ→ℕ):Prop where
  bound:∀i<p^a,c i≤d
  sparse:Sparse p a w c
  edge:∀i<p^a,∀j<p^a,i≠j → c i≤c j →
    Fast p a (c i+1) w i j ∨ c i<d ∧ c j=d ∧ Late p a d w i j (c i)

def shift (p a d:ℕ) (w:ℕ→ℤ) (c:ℕ→ℕ) (i:ℕ):ℤ:=
  let u:=i%p^a
  if c u<d then w u+(p:ℤ)^(a+c u) else w u

omit [Fact p.Prime] in
theorem read (X:u<p^a):shift p a d w c u=if c u<d then w u+(p:ℤ)^(a+c u) else w u:=by
  simp only [shift,Nat.mod_eq_of_lt X]

omit [Fact p.Prime] in
theorem preserves (p a d:ℕ) (w:ℕ→ℤ) (c:ℕ→ℕ):Preserve p a w (shift p a d w c) c:=by
  intro i X
  rw [read X]
  split
  · rw [Int.modEq_iff_dvd,←neg_sub,add_sub_cancel_left]
    exact dvd_neg.mpr (dvd_refl _)
  exact Int.ModEq.refl _

omit [Fact p.Prime] in
theorem holds (M:Preserve p a w w₀ c)
    (X:u<p^a) (Y:v<p^a) (U:c u≤c v) (B:c u≤d) (V:Fast p a (c u+1) w u v):
    Fast p a (d+1) w₀ u v:=by
  intro e E K R
  apply V e E K
  have P:=(M _ Y).of_dvd (pow_dvd_pow _ (by omega:e+(c u+1)≤a+c v))
  have Q:=(M _ X).of_dvd (pow_dvd_pow _ (by omega:e+(c u+1)≤a+c u))
  exact (P.sub Q).dvd_iff.mp ((pow_dvd_pow _ (by omega:e+(c u+1)≤e+(d+1))).trans R)

theorem breaks (X:u<p^a) (Y:v<p^a) (I:c u<d) (J:c v=d)
    (L:Late p a d w u v (c u)):Fast p a (d+1) (shift p a d w c) u v:=by
  obtain ⟨e,_,Z,E,R⟩:=L
  intro t _ T N
  have V:t=e:=le_antisymm (le_of_not_gt fun U=>Z.2 ((pow_dvd_pow _ U).trans T.1))
    (le_of_not_gt fun U=>T.2 ((pow_dvd_pow _ U).trans Z.1))
  rw [V,read X,read Y,ite_eq_left I,ite_eq_right (not_lt.mpr J.ge),R,←sub_sub] at N
  have D:=(show (p:ℤ)^(e+(d+1))∣(p:ℤ)^(e+d) by simpa using dvd_sub E N)
  have B:p^(e+d+1)∣p^(e+d):=by
    rw [←Int.natCast_dvd_natCast,Int.natCast_pow,Int.natCast_pow,add_assoc]
    exact D
  exact (Nat.not_le.mpr (Nat.pow_lt_pow_right (prime p).one_lt (Nat.lt_succ_self _)))
    (Nat.le_of_dvd (Nat.pow_pos (prime p).pos) B)

theorem Plan.fast (P:Plan p a d w c) (X:u<p^a) (Y:v<p^a) (N:u≠v) (U:c u≤c v):
    Fast p a (d+1) (shift p a d w c) u v:=by
  rcases P.edge u X v Y N U with V|⟨I,J,L⟩
  · exact holds (preserves _ _ _ _ _) X Y U (P.bound _ X) V
  exact breaks X Y I J L

theorem Plan.short (P:Plan p a d w c):Short p a (d+1) (shift p a d w c):=by
  intro i X j Y e E G
  have N:i≠j:=by rintro rfl;exact G.2 (by simp)
  rcases le_total (c i) (c j) with U|U
  · exact P.fast X Y N U e E G
  exact (P.fast Y X N.symm U).symm e E G

end Torus.Compression.Repair.Prune
