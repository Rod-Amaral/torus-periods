import TorusFiveArborSwapSlope
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

def Low (p a d:ℕ) (z w:ℕ→ℤ):Prop:=
  ∀i<p^(a+1), w i≡z i [ZMOD (p:ℤ)^(a+d)]

omit [Fact p.Prime] in
theorem Low.place (P:Low p a d z w) (X:x<p^(a+1)):
    (pt p w x).2≡(pt p z x).2 [ZMOD (p^(a+1+d):ℕ)]:=by
  rw [Int.natCast_pow,show a+1+d=a+d+1 by omega,pow_succ']
  exact (P _ X).mul_left'

omit [Fact p.Prime] in
theorem Low.lower (P:Low p a d z w)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (Z:o<p^(a+1))
    (L:Line (p^(a+1)) (p^(a+1+(d+1))) (pt p w x) (pt p w y) (pt p w o)):
    Line (p^(a+1)) (p^(a+1+d)) (pt p z x) (pt p z y) (pt p z o):=by
  have B (i:ℕ):(pt p w i).1≡(pt p z i).1 [ZMOD (p^(a+1):ℕ)]:=Int.ModEq.refl _
  exact line_congr (B x) (P.place X) (B y) (P.place Y) (B o) (P.place Z)
    (lowerLine L (Nat.le_succ _))

theorem new_line (P:Low p a d z w) (H:Feasible p (a+1) n z)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (Z:o<p^(a+1)) (I:x≠y) (J:x≠o) (K:y≠o)
    (E:Far p (a+1) e (pt p w x) (pt p w y) (pt p w o) W)
    (L:Line (p^(a+1)) (p^(a+1+(d+1))) (pt p w x) (pt p w y) (pt p w o)):
    ∃S,Meet p d (a+1+d) w S x y ∧ Meet p d (a+1+d) w S x o:=by
  have F:Far p (a+1) e (pt p z x) (pt p z y) (pt p z o) W:=E
  have G:Fixed p (a+1) (a+1+d+1) e (pt p z x) (pt p z y):=
    Classical.byContradiction fun N=>H.free _ X _ Y _ Z I J K (F.persist (P.lower X Y Z L) N n)
  rw [Fixed,show a+1+d+1+e=a+1+(e+d+1) by omega,pow_add _ (a+1),
    Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at G
  simp only [Tree.pt,pow_succ',←mul_sub,Int.mul_dvd_mul_iff_left
    (Int.natCast_ne_zero.mpr (prime p).ne_zero)] at G
  have U:=E.1
  apply along E L
  exact (((P _ Y).sub (P _ X)).of_dvd (pow_dvd_pow _ (by omega:e+d≤a+d))).dvd_iff.mpr G

theorem affine (P:Low p a d z w) (H:Feasible p (a+1) n z)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (Z:o<p^(a+1)) (I:x≠y) (J:x≠o) (K:y≠o)
    (L:Line (p^(a+1)) (p^(a+1+(d+1))) (pt p w x) (pt p w y) (pt p w o)):
    ∃S,Meet p d (a+1+d) w S x y ∧ Meet p d (a+1+d) w S x o:=by
  rcases farOr p (a+1) (pt p w x) (pt p w y) (pt p w o) with ⟨_,_,E⟩|⟨_,_,E⟩|⟨T,_⟩
  · exact new_line P H X Y Z I J K E L
  · obtain ⟨S,A,B⟩:=new_line P H X Z Y J I K.symm E (Repair.swap L)
    exact ⟨S,B,A⟩
  exact (I ((mod_nat.mp T).eq_of_lt_of_lt X Y)).elim

end Switch

end Torus.Compression.Repair.Prune
