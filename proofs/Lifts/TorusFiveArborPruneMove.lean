import TorusFiveArborPruneStable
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

def Reach (p a d:ℕ) (w:ℕ→ℤ) (c:ℕ→ℕ):Prop:=
  ∀i<p^a,∀j<p^a,∀e<a,Exact p e ((j:ℤ)-i) → (p:ℤ)^(e+(d+1))∣w j-w i →
    a+min (c i) (c j)≤e+d

omit [Fact p.Prime] in
theorem necessary (P:Preserve p a w w₀ c) (S:Short p a (d+1) w₀):Reach p a d w c:=by
  intro i X j Y e E T D
  by_contra G
  have B:=(P i X).of_dvd (pow_dvd_pow _ (by omega:e+(d+1)≤a+c i))
  have C:=(P j Y).of_dvd (pow_dvd_pow _ (by omega:e+(d+1)≤a+c j))
  exact S i X j Y e E T ((C.sub B).dvd_iff.mpr D)

def First (c:ℕ→ℕ) (i j:ℕ):Prop:=c i<c j ∨ c i=c j ∧ i<j

def Move (p a:ℕ) (w:ℕ→ℤ) (c:ℕ→ℕ) (i j:ℕ):Prop:=
  j<p^a ∧ i≠j ∧ Near p a w c i j ∧ First c i j

noncomputable def adjust (p a:ℕ) (w:ℕ→ℤ) (c:ℕ→ℕ) (i:ℕ):ℤ:=
  let u:=i%p^a
  if H:∃j,Move p a w c u j then w H.choose+(p:ℤ)^(a+c u) else w u

omit [Fact p.Prime] in
theorem adjust_read (X:u<p^a):
    adjust p a w c u=if H:∃j,Move p a w c u j then w H.choose+(p:ℤ)^(a+c u) else w u:=by
  simp only [adjust,Nat.mod_eq_of_lt X]

omit [Fact p.Prime] in
theorem respect (p a:ℕ) (w:ℕ→ℤ) (c:ℕ→ℕ):Preserve p a w (adjust p a w c) c:=by
  intro i X
  rw [adjust_read X]
  split
  next H=>
    obtain ⟨_,_,N,B⟩:=H.choose_spec
    have V:c i≤c H.choose:=by unfold First at B;omega
    unfold Near at N
    rw [min_eq_left V] at N
    apply Int.ModEq.trans _ N.symm
    rw [Int.modEq_iff_dvd,←neg_sub,add_sub_cancel_left]
    exact dvd_neg.mpr (dvd_refl _)
  exact Int.ModEq.refl _

omit [Fact p.Prime] in
theorem Stable.delta (S:Stable p a w c) (X:u<p^a) (Y:v<p^a) (I:u≠v)
    (N:Near p a w c u v) (F:First c u v):
    adjust p a w c u=w v+(p:ℤ)^(a+c u) ∧ adjust p a w c v=w v:=by
  have H:∃j,Move p a w c u j:=⟨v,Y,I,N,F⟩
  have K:=H.choose_spec
  have V:=S.matching X K.1 Y K.2.1 I K.2.2.1 N
  have Z:¬∃j,Move p a w c v j:=by
    rintro ⟨j,J,U,A,B⟩
    have R:=S.matching Y J X U I.symm A N.symm
    rw [R] at B
    unfold First at B F
    omega
  rw [adjust_read X,adjust_read Y,dite_eq_left H,dite_eq_right Z,V]
  exact ⟨rfl,rfl⟩

end Torus.Compression.Repair.Prune
