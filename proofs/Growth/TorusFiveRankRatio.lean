import TorusFiveRankCount
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

def loss (s k u:ℕ) := 2+4*(((2+(43+s))+2*32^(u+1)+2*s)*200^k)
def constant (s k u:ℕ) := 2*loss s k u*(16^(k+1)*(k+1).factorial*32^(u+2))

theorem ratio (ht:43+s+u<t) (hs:0<s) (room:1+s*3*(k+2)≤32^u)
    (room':16*(k+1)*(k+4)≤32^u)
    (lo:scaleTop (t+u)≤N) (hi:N≤scaleTop (t+u+1)) :
    (t+u)*(spoiled s (k+2) N).card ≤ constant s k u*(layer (k+2) N).card ∧
    0<(layer (k+2) N).card:=by
  have ht':0<t:=by omega
  have hy:43+s<scaleTop t:=by
    have q:t≤32^t:=Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
    exact (show 43+s<t by omega).trans_le (q.trans Nat.lt_two_pow_self.le)
  have count:=population (show 43<scaleTop t by omega) ht' room' lo hi
  have more:=spill hy hs room lo hi
  have size:rate (t+u+1)+2≤200*t:=by unfold rate;omega
  have pos:0<N:=lt_of_lt_of_le (by unfold scaleTop;positivity) lo
  have fact:0<t^(k+1)*N:=by positivity
  have best:32^t*(spoiled s (k+2) N).card ≤ loss s k u*t^k*N:=by
    apply more.trans
    apply Nat.mul_le_mul_right
    rw [loss,add_mul 2, mul_assoc 4 _ (t^k),mul_assoc _ (200^k),←mul_pow]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)))
  refine ⟨?_,Nat.pos_of_mul_pos_left (fact.trans_le count)⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<32^t*t^k)
  calc
    _ ≤ 32^t*t^k*(2*t*(spoiled s (k+2) N).card):=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 2*t^(k+1)*(32^t*(spoiled s (k+2) N).card):=by rw [pow_succ t k];ring
    _ ≤ 2*t^(k+1)*(loss s k u*t^k*N):=Nat.mul_le_mul_left _ best
    _ = 2*loss s k u*t^k*(t^(k+1)*N):=by ring
    _ ≤ _:=by apply (Nat.mul_le_mul_left _ count).trans;unfold constant;exact le_of_eq (by ring)

theorem sparse (hs:0<s) (k:ℕ) :
    ∃C:ℕ,∃N₀:ℕ,∀N≥N₀, heightIndex N*(spoiled s (k+2) N).card ≤ C*(layer (k+2) N).card ∧
      0<(layer (k+2) N).card:=by
  let u:=1+s*3*(k+2)+16*(k+1)*(k+4)
  have bu:u≤32^u:=Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  refine ⟨constant s k u,scaleTop (2*u+44+s),?_⟩
  intro N hn
  have big:=index_le hn
  have v:=index_bounds (lt_of_lt_of_le (Nat.one_lt_pow (by positivity) (by decide:1<2)) hn)
  let t:=heightIndex N-u
  have eq:heightIndex N=t+u:=by unfold t; omega
  rw [eq] at v ⊢
  exact ratio (by unfold t;omega) hs ((Nat.le_add_right _ _).trans bu)
    ((Nat.le_add_left _ _).trans bu) v.1 v.2.le

#print axioms sparse

end Torus.Distribution.Rank
