import TorusFiveWarpMore
namespace Torus.Refine.Warp
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}

theorem base (m b:ℕ) : Split m b 4 3 (paint m b):=by
  refine ⟨?_,fun e=>congrArg zig e,?_⟩
  · intro x
    unfold paint zig
    omega
  intro x y z xy xz yz h f a
  obtain ⟨i,j⟩:=zero_pair xy xz yz a (by exact_mod_cast same_paint h f a)
  have I (x:ℕ) : index m b 4 x <4:=Nat.mod_lt _ (by decide)
  exact ⟨zig_lock (I _) (I _) (by exact_mod_cast i),zig_lock (I _) (I _) (by exact_mod_cast j)⟩

def tri (r:ℕ):=r*(r+1)/2

theorem tri_step (r:ℕ) : tri (r+1)=tri r+(r+1):=by
  unfold tri
  rw [show (r+1)*(r+1+1)=r*(r+1)+2*(r+1) by ring]
  omega

theorem price (x:ℕ) (e:2≤x) :
    (x*2+2)*(x-2)≤(x*2-2)*x:=by
  obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le e
  rw [show 2+y-2=y by omega,show (2+y)*2-2=2+2*y by omega]
  nlinarith

theorem design (hm:0<m) (hr:2≤r) (b:ℕ) :
    ∃ k:ℕ,0<k ∧ k≤(2^r-2)*2^tri (r-1) ∧ ∃g,Split m b (2^r) k g:=by
  induction r,hr using Nat.le_induction with
  | base=>exact ⟨3,by decide,by decide,_,base m b⟩
  | succ r hr ih=>
    obtain ⟨k,hk,priceK,g,s⟩:=ih
    rw [pow_succ 2 r]
    refine ⟨_,by positivity,?_,_,s.more (by positivity) hm hk⟩
    have e:2^r≥2:=Nat.le_self_pow (by omega) _
    apply (Nat.mul_le_mul_left _ priceK).trans
    rw [←mul_assoc,Nat.add_sub_cancel]
    apply (Nat.mul_le_mul_right _ (price _ e)).trans
    rw [mul_assoc,←pow_add,show r+tri (r-1)=tri r by
      have:=tri_step (r-1);rw [Nat.sub_add_cancel (by omega)] at this;omega]

theorem cut (hm:0<m) (hr:2≤r) (bill:2^tri r≤b)
    (later:Clear m (b*2^r) 1 n) : Clear m b 1 (n+1):=by
  obtain ⟨k,_,v,g,s⟩:=design hm hr b
  have E:tri r = r+tri (r-1):=by
    have :=tri_step (r-1);rw [Nat.sub_add_cancel (by omega)] at this;omega
  have bound:k≤b:=by
    apply v.trans
    rw [E,pow_add] at bill
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans bill
  apply grow hm ((by positivity:0<2^tri r).trans_le bill) (by decide) (Nat.coprime_one_left m) g
    (fun x=>by rw [mul_one];exact (s.bound x).trans bound) _ later
  intro x y z xy xz yz h f a
  obtain ⟨i,j⟩:=s.rigid xy xz yz h f a
  exact ⟨s.same i,s.same j,h.extend (by positivity) i,f.extend (by positivity) j⟩

#print axioms cut
end Torus.Refine.Warp
