import TorusFiveWingDigit
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem exterior_cost (H:k∈take z h i p d j) (Y:y∈exterior h i) (r:K):
    wt 4 d r ((y:ℤ)-stem h i) (z y-p)≤power z (addr h i j k) y d r:=by
  have E: ((y:ℤ)-stem h i) ≡ (y:ℤ)-addr h i j k [ZMOD 9]:=
    (Int.ModEq.refl _).sub (base h i j k).symm
  have F:(z y-p) ≡ z y-z (addr h i j k) [ZMOD (3:ℤ)^(d+2)]:=
    (Int.ModEq.refl _).sub (mem_filter.mp H).2.symm
  unfold power wt
  apply sum_le_sum
  intro s _
  split
  next v=>
    have lim:s<2:=by
      by_contra! n
      apply (mem_filter.mp Y).2
      exact (Int.modEq_iff_dvd.mpr ((pow_dvd_pow (3:ℤ) n).trans v.1.1)).symm
    have X:Exact 3 s ((y:ℤ)-addr h i j k):=by
      have P:=E.of_dvd (show (3:ℤ)^s∣9 from pow_dvd_pow _ lim.le)
      have Q:=E.of_dvd (show (3:ℤ)^(s+1)∣9 from pow_dvd_pow _ lim)
      exact ⟨P.dvd_iff.mp v.1.1,fun t=>v.1.2 (Q.dvd_iff.mpr t)⟩
    have Z:=E.mul_left (r.val:ℤ)
    have L:((3:ℤ)^d*r.val*((y:ℤ)-stem h i)) ≡
          3^d*r.val*((y:ℤ)-addr h i j k) [ZMOD (3:ℤ)^(d+2)]:=by
      rw [mul_assoc,mul_assoc,pow_add]
      exact (show _ ≡ _ [ZMOD (3:ℤ)^d*9] from Z.mul_left')
    have A:matchAt 3 d s r ((y:ℤ)-addr h i j k) (z y-z (addr h i j k)):=by
      have g:(3:ℤ)^(s+1+d)∣3^(d+2):=pow_dvd_pow _ (show s+1+d≤d+2 by omega)
      exact (F.symm.of_dvd g).trans (v.2.trans (L.of_dvd g))
    rw [ite_eq_left ⟨X,A⟩]
  exact Nat.zero_le _

theorem claim (H:k∈take z h i p d j) (g:d≤4) (cap:FitsSlots 3 4 4 z) (r:K) (good:r≠0 ∨ d=4):
    outside z h i p d r+
    (∑l:K,∑m:K,power z (addr h i j k) (addr h i l m) d r)≤27:=by
  let f:=fun x:K×K=>addr h i x.1 x.2
  let S:=univ.image f
  let cost:=fun y=>power z (addr h i j k) y d r
  have D:Disjoint (exterior h i) S:=by
    apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨⟨l,m⟩,_,rfl⟩:=mem_image.mp h2
    exact (mem_filter.mp h1).2 (base h i l m)
  have L:exterior h i∪S⊆range 81:=by
    intro x hx
    rcases mem_union.mp hx with g|g
    · exact (mem_filter.mp g).1
    obtain ⟨⟨l,m⟩,_,rfl⟩:=mem_image.mp g
    exact mem_range.mpr (lt h i l m)
  have Q:=sum_le_sum_of_subset_of_nonneg (f:=cost) L (fun _ _ _=>Nat.zero_le _)
  rw [sum_union D] at Q
  have X:outside z h i p d r≤∑y∈exterior h i,cost y:=sum_le_sum (fun _ t=>exterior_cost H t r)
  apply le_trans _ (Q.trans (show ∑y∈range 81,cost y≤27 from
    cap.bound _ (lt h i j k) d g _ good))
  apply Nat.add_le_add X
  unfold S f
  rw [sum_image (inj h i).injOn,Fintype.sum_prod_type]

theorem ray_cost (H:k∈part z h i p d j u) (n:l≠j)
    (Q:m∈part z h i p d l (u+r*(l-j))) :
    9≤power z (addr h i j k) (addr h i l m) d r:=by
  obtain ⟨x,hx⟩:=mem H
  obtain ⟨y,hy⟩:=mem Q
  refine earns (h:=2) (X:=(l.val:ℤ)-j.val+3*m.val-3*k.val)
    (Y:=((u+r*(l-j)).val:ℤ)-u.val+3*y-3*x) (by decide) ?_ ?_ ?_ ?_
  · simp only [addr,put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
  · simpa [show (3:K)=0 by decide] using sub_ne_zero.mpr n
  · rw [hy,hx,show 2+d=d+2 by omega];ring
  · simp [show (3:K)=0 by decide]

theorem total_at (H:k∈part z h i p d j u) (cap:FitsSlots 3 4 4 z) (r t:K) (g:d≤4) (good:r≠0 ∨ d=4) :
    outside z h i p d r+9*beam (arr z h i p d) j u r+
      power z (addr h i j k) (addr h i j t) d r≤27:=by
  let W:=fun l m=>power z (addr h i j k) (addr h i l m) d r
  have L (l:K) (n:l≠j):9*arr z h i p d l (u+r*(l-j)) ≤ ∑m:K,W l m:=by
    let S:=part z h i p d l (u+r*(l-j))
    calc
      _ =∑_∈S,9:=by rw [sum_const,smul_eq_mul,mul_comm];rfl
      _ ≤∑m∈S,W l m:=sum_le_sum (fun _ h=>ray_cost H n h)
      _ ≤ _:=sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=>Nat.zero_le _)
  have D:=claim (parent H) g cap r good
  have T:W j t≤∑m:K,W j m:=single_le_sum (f:=W j) (fun _ _=>Nat.zero_le _) (mem_univ t)
  obtain ⟨e,A,B,C⟩:=Group.trio j
  have P:=L _ A.symm
  have Q:=L _ B.symm
  rw [add_sub_cancel_left,mul_one] at P
  rw [sub_right_comm,sub_self,zero_sub,mul_neg,mul_one,←sub_eq_add_neg] at Q
  change outside z h i p d r+(∑l:K,∑m:K,W l m)≤27 at D
  conv at D=>lhs;rhs;lhs;rw [e]
  rw [sum_insert (by simp [A,B]),sum_pair C] at D
  unfold beam
  change _+W j t≤27
  omega

#print axioms total_at

end Torus.Pencil.Fuse.Wing
