import TorusFiveWingIndex
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def augment (p:ℤ) (d:ℕ) (u:K) := p+3^d*u.val
def hits (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) : ℕ:=
    ∑j:K,∑k:K,if z (addr h i j k) ≡ p [ZMOD (3:ℤ)^d] then 1 else 0
def bulk (z:ℕ→ℤ) (h:K) (p:ℤ) (d:ℕ) : ℕ:=∑i:K,hits z h i p d
def tag (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (u:K) :=hits z h i (augment p d u) (d+1)
def strip (z:ℕ→ℤ) (h:K) (p:ℤ) (d:ℕ) (u:K) :=bulk z h (augment p d u) (d+1)

theorem weight_tag {s:ℕ} (d:ℕ) (p q X:ℤ) (r:K) :
    matchAt 3 d s r (3^s*X) (q-p) ↔
      q ≡ augment p (d+s) (r*X) [ZMOD (3:ℤ)^(d+s+1)]:=by
  have E: ((r.val:ℤ)*X) ≡ (r*(X:K)).val [ZMOD 3]:=by
    rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff]
    simp
  have D:3^(d+s)*((r.val:ℤ)*X) ≡ 3^(d+s)*(r*(X:K)).val [ZMOD (3:ℤ)^(d+s+1)]:=by
    rw [pow_succ];exact E.mul_left'
  unfold matchAt augment
  simp only [Nat.cast_ofNat,show s+1+d=d+s+1 by omega,
    show (3:ℤ)^d*r.val*(3^s*X)=3^(d+s)*(r.val*X) by rw [pow_add];ring]
  constructor
  · intro H
    simpa only [add_sub_cancel] using (H.trans D).add_left p
  intro H
  exact (by simpa only [add_sub_cancel_left] using H.sub (Int.ModEq.refl p) :
    q-p ≡ 3^(d+s)*(r*(X:K)).val [ZMOD (3:ℤ)^(d+s+1)]).trans D.symm

def charge (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (r a b:K) :=
   ∑j:K,∑k:K,wt 4 d r ((addr a b j k:ℤ)-stem h i) (z (addr a b j k)-p)

theorem first_charge (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (r a b:K) (ne:a≠h):
    charge z h i p d r a b=tag z a b p d (r*(a-h)):=by
  unfold charge tag hits
  refine sum_congr rfl fun j _=>sum_congr rfl fun k _=>?_
  rw [wt_exact r d (by decide:0<4) (apart_low a b j k h i ne)]
  have L:=weight_tag (s:=0) d p (z (addr a b j k)) ((addr a b j k:ℤ)-stem h i) r
  simp only [pow_zero,one_mul,Int.cast_sub,Int.cast_natCast,stem,addr,put_cast,add_zero] at L
  simp only [stem,addr,pow_zero]
  split
  next v=>exact (ite_eq_left (L.mp v)).symm
  next v=>exact (ite_eq_right (mt L.mpr v)).symm

theorem second_charge (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (r b:K) (ne:b≠i):
    charge z h i p d r h b=3*tag z h b p (d+1) (r*(b-i)):=by
  unfold charge tag hits
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [wt_exact r d (by decide:1<4) (apart_next h b j k i ne)]
  let X:ℤ:=(b.val:ℤ)+3*(j.val+3*(k.val:ℤ))-i.val
  have E:((addr h b j k:ℤ)-stem h i)=3^1*X:=by
    simp only [X,stem,addr,put,ZMod.val_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero];ring
  have L:(X:K)=b-i:=by simp [X,show (3:K)=0 by decide]
  rw [E]
  simp only [weight_tag,L]
  split_ifs <;> norm_num

#print axioms first_charge
#print axioms second_charge

end Torus.Pencil.Fuse.Wing
