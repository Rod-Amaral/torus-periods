import TorusFiveArborSixthSheet
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Sixth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

abbrev Matrix3:=ZMod 3→ZMod 3→ZMod 3
variable {F G:Matrix3}

def count (F:Matrix3) (i c:T):ℕ:=∑j:T,if F i j=c then (1:ℕ) else 0
def total (F:Matrix3) (c:T):ℕ:=∑i:T,count F i c

theorem repeated (P:F i j=c) (kt:k≠j) (Q:F i k=c):2≤count F i c:=by
  rw [count,←card_filter]
  exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,P⟩,k,mem_filter.mpr ⟨mem_univ _,Q⟩,kt.symm⟩

theorem twice (li:l≠i) (X:2≤count F i c) (Y:2≤count F l c):4≤total F c:=by
  obtain ⟨m,mi,ml⟩:=other li
  rw [total,three i l m li.symm mi.symm ml.symm,sum_insert (by simp [li.symm,mi.symm]),
    sum_insert (by simp [ml.symm]),sum_singleton]
  omega

theorem Sheet.heavy (D:Sheet z p i r):∃c:T,4≤total (labels z p i r) c:=by
  let F:=labels z p i r
  obtain ⟨j,k,N,P⟩:=(D.first.restrict (0:T)).duplicate (by decide)
  obtain ⟨u,v,B,Q⟩:=(D.first.restrict (1:T)).duplicate (by decide)
  obtain ⟨m,t,C,R⟩:=(D.first.restrict (2:T)).duplicate (by decide)
  have J:2≤count F 0 (F 0 j):=repeated rfl N ((D.labelEq _ _ _ _).mpr P)
  have L:2≤count F 1 (F 1 u):=repeated rfl B ((D.labelEq _ _ _ _).mpr Q)
  have M:2≤count F 2 (F 2 m):=repeated rfl C ((D.labelEq _ _ _ _).mpr R)
  rcases repeatedTwice (A:=2) D.first D.slice.flat (by decide:(1:T)≠0)
      (by decide:(2:T)≠0) (by decide) B Q C R j with E|E|E
  · have H:F 0 j=F 1 u:=(D.labelEq _ _ _ _).mpr E
    rw [H] at J
    exact ⟨_,twice (by decide:(1:T)≠0) J L⟩
  · have H:F 0 j=F 2 m:=(D.labelEq _ _ _ _).mpr E
    rw [H] at J
    exact ⟨_,twice (by decide:(2:T)≠0) J M⟩
  have H:F 1 u=F 2 m:=(D.labelEq _ _ _ _).mpr E
  rw [H] at L
  exact ⟨_,twice (by decide:(2:T)≠1) L M⟩

theorem Sheet.shared (D:Sheet z p i r) (G:Sheet z p l r) (li:l≠i)
    (k m:T):total (labels z p l r) (labels z p i r k m)≤3:=by
  have P:=put_lt k (put_lt m (by decide:0<3^2))
  have L:=D.hold _ P
  rw [load_step D.H.lip,cross] at L
  have X:9*total (labels z p l r) (labels z p i r k m)≤27:=by
    apply le_trans _ (le_trans (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ l))
      (le_trans (Nat.le_add_right _ _) L))
    rw [sum_digits 3 3,total,mul_sum]
    apply sum_le_sum
    intro a _
    rw [sum_digits 3 2,count,mul_sum]
    apply sum_le_sum
    intro b _
    split
    · next e=>
      rw [mul_one]
      apply le_trans (show 9≤∑_∈range (3^2),1 by simp)
      apply sum_le_sum
      intro y hy
      have W:=mem_range.mp hy
      exact (ite_eq_left ⟨li,(mark_iff (D.same4 _ P)
        (G.same4 _ (put_lt a (put_lt b W)))).mp ((G.stable a b W).trans e).symm⟩).ge
    rw [mul_zero]
    exact Nat.zero_le _
  omega

#print axioms Sheet.heavy
#print axioms Sheet.shared

end Sixth

end Torus.Pencil.Trio.Reach
