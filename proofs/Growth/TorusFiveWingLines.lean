import TorusFiveWingCosts
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def allowance (a:ℕ) (N:Map') (r:K):Prop:=∀i u:K,0<N i u → a+beam N i u r≤9

theorem allowance.line {a:ℕ} (H:allowance a M r) (P:∀i u,M i u≤6) (u:K) :
    M 0 u+M 1 (u+r)+M 2 (u-r)≤max 6 (2*(9-a)):=by
  have E (V:0<M 0 u):=H 0 u V
  have F (V:0<M 1 (u+r)):=H 1 (u+r) V
  have G (V:0<M 2 (u-r)):=H 2 (u-r) V
  simp only [beam,show (0:K)+1=1 by decide,show (0:K)-1=2 by decide,
    show (1:K)+1=2 by decide,show (1:K)-1=0 by decide,
    show (2:K)+1=0 by decide,show (2:K)-1=1 by decide,add_sub_cancel_right,
    sub_add_cancel,(by decide:∀u r:K,u+r+r=u-r) u r,(by decide:∀u r:K,u-r-r=u+r) u r] at E F G
  have:=P 0 u
  have:=P 1 (u+r)
  have:=P 2 (u-r)
  omega

theorem allowance.total {a:ℕ} (H:allowance a M r) (P:∀i u,M i u≤6) :
    (∑i:K,∑u:K,M i u)≤3*max 6 (2*(9-a)):=by
  have W:(∑u:K,(M 0 u+M 1 (u+r)+M 2 (u-r)))≤∑_u:K,max 6 (2*(9-a)):=
    sum_le_sum (fun u _=>H.line P u)
  rw [sum_add_distrib,sum_add_distrib,
      show (∑u:K,M 1 (u+r))=∑u:K,M 1 u from Equiv.sum_comp (Equiv.addRight r) (M 1),
      show (∑u:K,M 2 (u-r))=∑u:K,M 2 u by
        simp_rw [sub_eq_add_neg];exact Equiv.sum_comp (Equiv.addRight (-r)) (M 2)] at W
  rw [sum3 _ 0,zero_add,show (0:K)-1=2 by decide]
  simpa only [sum_const,card_univ,ZMod.card,smul_eq_mul] using W

theorem simultaneous (H:within M x y) (P:∀i u,points (M i u)≤6)
    (Q:24<(∑i:K,∑u:K,points (M i u))):x≤4 ∧ y≤4:=by
  have A:allowance x (loadMap M) 1:=fun i u W=>(H i u W).1
  have B:allowance y (loadMap M) 2:=fun i u W=>(H i u W).2.1
  have V:=A.total P
  have U:=B.total P
  unfold loadMap at V U
  omega

#print axioms allowance.total
#print axioms simultaneous

end Torus.Pencil.Fuse.Wing
