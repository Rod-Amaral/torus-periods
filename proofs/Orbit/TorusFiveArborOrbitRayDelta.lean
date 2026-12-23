import TorusFiveArborOrbitRayExact
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}


def Follows (s:ℕ) (c w:ℕ→R):Prop:=
  ∀a:ℕ,w (a+s)=∑ j∈range s,c j*w (a+j)

def delta (f:ℕ→ℕ→R):ℕ→ℕ→ℕ→R
  | 0=>f
  | d+1=>fun a b=>delta f d a (b+1)-delta f d (a+1) b

theorem delta_step (f:ℕ→ℕ→R) (d a b:ℕ):
    delta f (d+1) a b=delta f d a (b+1)-delta f d (a+1) b:=rfl

theorem Follows.zero (H:Follows s c w) (Z:∀a<s,w a=0):∀a,w a=0:=by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih=>
    by_cases K:a<s
    · exact Z _ K
    rw [←Nat.sub_add_cancel (le_of_not_gt K),H _]
    apply sum_eq_zero
    intro i I
    have :=mem_range.mp I
    rw [ih _ (by omega),mul_zero]

theorem Follows.left (H:Follows s c w) (d b:ℕ):
    Follows s c (fun a=>delta (fun u v=>w u*w v) d a b):=by
  induction d generalizing b with
  | zero=>
    intro a
    simp only [delta,H a,sum_mul,mul_assoc]
  | succ d ih=>
    intro a
    simp only [delta_step]
    have G:=(ih (b+1)) a
    have L:=(ih b) (a+1)
    dsimp only at G L
    rw [G,add_right_comm a s 1,L]
    simp only [mul_sub,sum_sub_distrib,add_right_comm a 1]

theorem Follows.right (H:Follows s c w) (d a:ℕ):
    Follows s c (delta (fun u v=>w u*w v) d a):=by
  induction d generalizing a with
  | zero=>
    intro b
    simp only [delta,H b,mul_sum]
    exact sum_congr rfl fun i _=>mul_left_comm _ _ _
  | succ d ih=>
    intro b
    simp only [delta_step]
    rw [add_right_comm b s 1,(ih a) (b+1),(ih (a+1)) b]
    simp only [mul_sub,sum_sub_distrib,add_right_comm b 1]

theorem Follows.diagonal (H:Follows s c w)
    (Z:∀a<s,∀b<s,delta (fun u v=>w u*w v) d a b=0) (K:d≤n):
    delta (fun u v=>w u*w v) n=0:=by
  induction n,K using Nat.le_induction with
  | base=>
    funext a b
    exact (H.right d a).zero (fun j J=>(H.left d j).zero (fun i I=>Z i I j J) a) b
  | succ n _ ih=>
    funext a b
    simp only [delta_step,ih,Pi.zero_apply,sub_zero]


end
end Torus.OrbitRay
