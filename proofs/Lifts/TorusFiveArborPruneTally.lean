import TorusFiveArborPruneForce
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

theorem many (S:Stable p (k+(a+1)) z c) (H:Feasible p (k+(a+1)) n z)
    (T:a+1+(b+1)<heightIndex p (a+1)) (U:u<p^k):
    Three p a k u b c:=by
  obtain ⟨w,W,M⟩:=Orders.sectionGraph (H.raise_height (Nat.le_add_right n k)) U
  simpa only [zero_add] using forced S M W.lip T

theorem demands (A:Auto p (k+(a+1)) m d z) (H:Lip p z)
    (T:a+1+(b+1)<heightIndex p (a+1)) (U:u<p^k):
    Three p a k u b (demand p (k+(a+1)) d (poll p (k+(a+1)) m d z)):=by
  have E:=(A.build H).1
  obtain ⟨⟨B,_⟩,_⟩:=A
  exact many ((demand_stable B).change (respect _ _ _ _)) E T U

theorem tally729 (A:Auto 3 5 1 6 z) (H:Lip 3 z):
    let c:=demand 3 5 6 (poll 3 5 1 6 z)
    Three 3 4 0 0 5 c ∧ (∀i<3,Three 3 3 1 i 4 c) ∧ (∀i<9,Three 3 2 2 i 2 c) ∧
      (∀i<27,Three 3 1 3 i 1 c):=by
  refine ⟨demands A H ?_ (by decide),fun i I=>demands A H ?_ I,fun i I=>demands A H ?_ I,
    fun i I=>demands A H ?_ I⟩
  · exact lt_of_lt_of_eq (by decide:4+1+(5+1)<12) Torus.Pencil.Fuse.Arbor.twelfth.symm
  · exact lt_of_lt_of_eq (by decide:3+1+(4+1)<10) Torus.Pencil.Fuse.Wing.tenth.symm
  · exact lt_of_lt_of_le (by decide) (odd_index (by decide) (by decide))
  exact lt_of_lt_of_le (by decide) (odd_index (by decide) (by decide))

def Paired (a k b:ℕ) (z:ℕ→ℤ) (i:ℕ):Prop:=
  ∃v:ℤ,Votes 3 a k b z i v

theorem at_least (A:Auto p a k d z) (X:u<p^a)
    (L:b≤demand p a d (poll p a k d z) u):∃v:ℤ,Votes p a k b z u v:=
  ⟨_,(A.2 _ X).lower L⟩

theorem triple729 (A:Auto 3 5 1 6 z) (H:Lip 3 z):
    ∃i<243,∃j<243,∃l<243,i≠j ∧ i≠l ∧ j≠l ∧
      Paired 5 1 6 z i ∧ Paired 5 1 6 z j ∧ Paired 5 1 6 z l:=by
  obtain ⟨i,X,j,Y,l,Z,I,J,K,P,Q,R⟩:=(tally729 A H).1
  simp only [pow_zero,one_mul,zero_add] at P Q R
  exact ⟨i,X,j,Y,l,Z,I,J,K,at_least A X P,at_least A Y Q,at_least A Z R⟩

end Torus.Compression.Repair.Prune
