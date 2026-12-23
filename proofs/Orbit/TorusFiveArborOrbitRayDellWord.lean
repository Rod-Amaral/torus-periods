import TorusFiveArborOrbitRayDell
namespace Torus.Duplex.Dell
open Finset Forest
open scoped Classical
noncomputable section
variable {α β K L:Type} {n m k h d r a b q:ℕ}

def round (w:Word h):Prop:=straight w ∧ w.head?≠w.getLast?

def Safe {K:Type} [CommRing K] (X:Fin h → K×K) (m:ℕ):Prop:=
  ∀w:Word h,w.length≤m → round w → (prod X w).disc≠0

def Away {K:Type} [CommRing K] (X:Fin h → K×K) (m:ℕ):Prop:=
  ∀w:Word h,w.length≤m → straight w → w≠[] → (prod X w).c≠0

variable [Field K] {X:Fin h → K×K} {i j:Fin h} {u v w:Word h}

theorem one_disc (D:(2:K)≠0) (p:K×K) (P:(base p).det≠0):(base p).disc≠0:=by
  have B:(4:K)≠0:=by convert mul_ne_zero D D using 1;norm_num
  have E:(base p).tr=0:=by simp [base,Mat.tr]
  rw [Mat.disc,E,zero_pow (by decide:2≠0),zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero B P)

theorem Safe.closed (D:(2:K)≠0) (H:∀i,(base (X i)).det≠0) (V:Safe X m)
    (L:w.length≤m) (N:w≠[]) (S:straight w):(prod X w).disc≠0:=by
  induction w using WellFounded.induction (measure (List.length (α:=Fin h))).wf with
  | h w ih=>
    by_cases E:w.head?=w.getLast?
    · obtain ⟨i,u,rfl⟩:=List.exists_cons_of_ne_nil N
      by_cases W:u=[]
      · subst u
        rw [prod_one]
        exact one_disc D _ (H i)
      obtain ⟨j,J⟩:=List.getLast?_eq_some_iff.mp
        (show u.getLast?=some i by
          cases u with
          | nil=>contradiction
          | cons a t=>simpa [List.getLast?_cons] using E.symm)
      subst u
      have U:straight j:=((List.isChain_append.mp (List.IsChain.tail S)).1)
      have K:j≠[]:=by
        intro A
        subst j
        simp [straight] at S
      have A:j.length<(i::(j++[i])).length:=by simp
      have R:=ih j A (A.le.trans L) K U
      rw [prod,prod_mul,prod_one,←Mat.assoc,base_wrap]
      exact mul_ne_zero (pow_ne_zero _ (H _)) R
    exact V _ L ⟨S,E⟩

end
end Torus.Duplex.Dell
