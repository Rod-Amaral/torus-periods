import TorusFiveArborPrunePlan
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

theorem Plan.build (R:Plan p a d w c)
    (H:Feasible p (a+k) n z)
    (Q:∀i<p^a,∃u<p^(a+k),i≡u [MOD p^a] ∧ w i=z u)
    (V:Enough p a k z w c):Feasible p a (a+(d+1)) (shift p a d w c) ∧
      Short p a (d+1) (shift p a d w c):=by
  refine ⟨clear (obstruction H Q V) R.sparse (preserves _ _ _ _ _) R.bound ?_,R.short⟩
  apply lip (preserves _ _ _ _ _) H.lip Q
  intro i
  simp only [shift,Nat.mod_mod]

theorem Plan.block (R:Plan p a d w c)
    (H:Feasible p (a+k) n z)
    (Q:∀i<p^a,∃u<p^(a+k),i≡u [MOD p^a] ∧ w i=z u)
    (V:Enough p a k z w c):Block p a (a+(d+1)):=
  ⟨d,rfl,_,R.build H Q V⟩

/-- Only one endpoint of a colliding pair needs to pass this test. -/
def Leaf (p a d:ℕ) (w:ℕ→ℤ) (i j b:ℕ):Prop:=
  Late p a d w i j b ∧ ∀l<p^a,i≠l → j≠l → Fast p a (b+1) w i l

def Flexible (p a d:ℕ) (w:ℕ→ℤ):Prop:=
  ∀i<p^a,∀j<p^a,i≠j → ¬Fast p a (d+1) w i j →
    (∃b,Leaf p a d w i j b) ∨ ∃b,Leaf p a d w j i b

omit [Fact p.Prime] in
theorem Late.lt (L:Late p a d w u v b):b<d:=by
  obtain ⟨_,_,_,_,_⟩:=L
  omega

omit [Fact p.Prime] in
theorem Late.blocks (L:Late p a d w u v b) (J:t≤d):¬Fast p a (t+1) w u v:=by
  obtain ⟨e,E,T,N,_⟩:=L
  exact fun Q=>Q _ E T ((pow_dvd_pow _ (by omega:e+(t+1)≤e+(d+1))).trans N)

omit [Fact p.Prime] in
theorem Leaf.unique (L:Leaf p a d w u v b) (I:t<p^a) (N:u≠t) (Q:¬Fast p a (d+1) w u t):v=t:=by
  by_contra G
  have B:=L.1.lt
  apply Q
  intro e E Z A
  exact L.2 _ I N G _ E Z ((pow_dvd_pow _ (by omega:e+(b+1)≤e+(d+1))).trans A)

def Take (p a d:ℕ) (w:ℕ→ℤ) (i b:ℕ):Prop:=
  ∃j<p^a,i≠j ∧ Leaf p a d w i j b ∧ (i<j ∨ ¬∃t,Leaf p a d w j i t)

noncomputable def schedule (p a d:ℕ) (w:ℕ→ℤ) (i:ℕ):ℕ:=
  if H:∃b,Take p a d w i b then H.choose else d

omit [Fact p.Prime] in
theorem same_or_take (p a d:ℕ) (w:ℕ→ℤ) (i:ℕ):
    schedule p a d w i=d ∨ Take p a d w i (schedule p a d w i):=by
  unfold schedule
  split
  next H=>exact .inr H.choose_spec
  exact .inl rfl

omit [Fact p.Prime] in
theorem scheduled (p a d:ℕ) (w:ℕ→ℤ) (i:ℕ):schedule p a d w i≤d:=by
  rcases same_or_take p a d w i with P|⟨_,_,_,Q,_⟩
  · exact P.le
  exact Q.1.lt.le

omit [Fact p.Prime] in
theorem moved (A:schedule p a d w u<d):Take p a d w u (schedule p a d w u):=
  (same_or_take p a d w u).resolve_left A.ne

end Torus.Compression.Repair.Prune
