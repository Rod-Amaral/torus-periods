import TorusFiveFuseMatch
namespace Torus.Pencil.Fuse
open Finset

open Torus.Tree
variable {z:ℕ→ℤ} {p q:ℤ} {a b i j k l u v w r:K} {x y d h:ℕ}
variable {e f g:Map} {pre:K→ℕ} {R:ℕ}

theorem next_diff (empty:∀i j,side e r i (e i j)=0) (i j k:K):
    e (i+1) k≠e i j+r:=by
  intro h
  have H:=held e (i+1) k
  rw [h] at H
  have E:=empty i j
  unfold side at E;omega

theorem prev_diff (empty:∀i j,side e r i (e i j)=0) (i j k:K):
    e (i-1) k≠e i j-r:=by
  intro h
  have H:=held e (i-1) k
  rw [h] at H
  have E:=empty i j
  unfold side at E;omega

theorem rotate : ∀u v w y r:K,v≠u+r→w≠u-r→v≠y+r→w≠y-r→w≠v+r→u=y:=by decide +kernel

theorem uniform (empty:∀i j,side e r i (e i j)=0) (i j k:K):e i j=e i k:=by
  apply rotate _ (e (i+1) 0) (e (i-1) 0) _ r (next_diff empty i j 0)
    (prev_diff empty i j 0) (next_diff empty i k 0) (prev_diff empty i k 0)
  rw [show i-1=i+1+1 from (by decide:∀i:K,i-1=i+1+1) i]
  exact next_diff empty (i+1) 0 0

theorem forced (L:Ledger e f g pre R) (nz:r≠0) (hot:9<pre (-r))
    (lots:27≤R) (extra:pre r=0→27<R) : ∃i j,g i j=0:=by
  by_contra! h
  have empty (i j:K):side e r i (e i j)=0:=by
    by_contra! n
    apply h i j
    apply locked L
    intro t ht
    rcases signs r t nz ht with rfl|rfl <;> omega
  have run (i:K):e (i+1) 0=e i 0:=by
    by_contra n
    have rr:=next_diff empty i 0 0
    have V:e (i+1) 0=e i 0+ -r:=by
      have W:∀x y r:K,r≠0→x≠y→x≠y+r→x=y+ -r:=by decide +kernel
      exact W _ _ r nz n rr
    have F:3≤size e (i+1) (e i 0+ -r):=by
      unfold size
      rw [filter_true_of_mem (fun j _=>(uniform empty (i+1) j 0).trans V),tri]
    have H:=L.third i 0 (-r) (neg_ne_zero.mpr nz)
    unfold side at H
    omega
  have same0 (i j:K):e i j=e 0 0:=by
    rw [uniform empty i j 0]
    have U:=run 0
    rw [zero_add] at U
    have V:=run (0-1)
    rw [sub_add_cancel] at V
    rcases cycle i with p|p|p <;> rw [p] <;> first | exact U | exact V.symm
  obtain ⟨i,j,E⟩:=paints L nz hot lots extra (e 0 0+1)
  rw [same0 i j] at E
  simp at E

#print axioms forced

end Torus.Pencil.Fuse
