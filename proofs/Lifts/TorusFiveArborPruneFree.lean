import TorusFiveArborPruneLive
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

/-- Exclude two neighbors whose thresholds are both at least the central threshold. -/
def Sparse (p a:ℕ) (w:ℕ→ℤ) (c:ℕ→ℕ):Prop:=
  ∀i<p^a,∀j<p^a,∀l<p^a,i≠j → i≠l → j≠l → c i≤c j → c i≤c l →
    Fast p a (c i+1) w i j ∨ Fast p a (c i+1) w i l

def Preserve (p a:ℕ) (w w₀:ℕ→ℤ) (c:ℕ→ℕ):Prop:=
  ∀i<p^a,w₀ i≡w i [ZMOD (p:ℤ)^(a+c i)]

omit [Fact p.Prime] in
theorem preserve_pt (P:Preserve p a w w₀ c) (X:u<p^a) (B:b≤c u):
    (pt p w₀ u).2≡(pt p w u).2 [ZMOD (p^(a+(b+1)):ℕ)]:=by
  rw [Int.natCast_pow,←Nat.add_assoc,pow_succ']
  exact ((P _ X).of_dvd (pow_dvd_pow _ (Nat.add_le_add_left B a))).mul_left'

omit [Fact p.Prime] in
theorem free_at (E:Obstruction p a w c) (S:Sparse p a w c) (P:Preserve p a w w₀ c)
    (X:u<p^a) (Y:v<p^a) (T:t<p^a) (I:u≠v) (J:u≠t) (K:v≠t)
    (U:c u≤c v) (V:c u≤c t) (B:c u≤d)
    (L:Line (p^a) (p^(a+(d+1))) (pt p w₀ u) (pt p w₀ v) (pt p w₀ t)):False:=by
  have Q:=lowerLine L (Nat.succ_le_succ B)
  have C (i:ℕ):(pt p w₀ i).1≡(pt p w i).1 [ZMOD (p^a:ℕ)]:=Int.ModEq.refl _
  have M:=line_congr (C u) (preserve_pt P X le_rfl) (C v) (preserve_pt P Y U)
    (C t) (preserve_pt P T V) Q
  have R:=E _ X _ Y _ T I J K _ le_rfl U V M
  exact (S _ X _ Y _ T I J K U V).elim R.1 R.2

omit [Fact p.Prime] in
theorem clear (E:Obstruction p a w c) (S:Sparse p a w c) (P:Preserve p a w w₀ c)
    (B:∀i<p^a,c i≤d) (V:Lip p w₀):Feasible p a (a+(d+1)) w₀:=by
  refine ⟨V,?_⟩
  intro i X j Y l T I J K L
  by_cases A:c i≤c j ∧ c i≤c l
  · exact free_at E S P X Y T I J K A.1 A.2 (B _ X) L
  by_cases A':c j≤c l
  · exact free_at E S P Y T X K I.symm J.symm A' (by omega) (B _ Y) (rotateLine L)
  exact free_at E S P T X Y J.symm K.symm I (by omega) (by omega) (B _ T)
    (rotateLine (rotateLine L))

theorem lip (P:Preserve p a w w₀ c) (H:Lip p z)
    (Q:∀i<p^a,∃u<p^(a+k),i≡u [MOD p^a] ∧ w i=z u)
    (R:∀i,w₀ i=w₀ (i%p^a)):Lip p w₀:=by
  intro j i u L
  by_cases J:a≤j
  · have V:i%p^a=u%p^a:=mod_nat.mp ((pow_dvd_pow _ J).trans L)
    rw [R i,R u,V,sub_self];exact dvd_zero _
  have M (x:ℕ):∃y:ℕ,(x:ℤ)≡y [ZMOD (p:ℤ)^j] ∧ w₀ x≡z y [ZMOD (p:ℤ)^j]:=by
    have X:=Nat.mod_lt x (Nat.pow_pos (prime p).pos (n:=a))
    obtain ⟨y,_,A,T⟩:=Q _ X
    refine ⟨y,?_,?_⟩
    · apply Int.ModEq.of_dvd (pow_dvd_pow _ (show j≤a by omega))
      rw [←Int.natCast_pow,Int.natCast_modEq_iff]
      exact (Nat.mod_modEq _ _).symm.trans A
    rw [R x,←T]
    exact (P _ X).of_dvd (pow_dvd_pow _ (by omega:j≤a+c (x%p^a)))
  obtain ⟨x,X,I⟩:=M i
  obtain ⟨y,Y,U⟩:=M u
  exact (U.sub I).dvd_iff.mpr (H ((Y.sub X).dvd_iff.mp L))

end Torus.Compression.Repair.Prune
