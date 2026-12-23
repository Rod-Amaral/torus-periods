import TorusFiveArborOrderHead
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks
def slice (a d J:ℕ) (s:F) (z:ℕ→ℤ) (x:ℕ):ℕ:=
  ∑y∈range (p^a), if Exact p J ((y:ℤ)-x) then wt a d s ((y:ℤ)-x) (z y-z x) else 0

def Peak (p a J d:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  J<a ∧ ∃v<p^J,
    (∀x<p^(a-J),∀y<p^(a-J),(p:ℤ)^(J+d) ∣ z (v+p^J*y)-z (v+p^J*x)) ∧
    ∀s:ZMod p,s≠0 → ∃x<p^(a-J),p^(a-1)≤2*slice a d J s z (v+p^J*x)

omit [Fact p.Prime] in
theorem slice_le :slice a d J r z x≤load a d r z x:=by
  apply sum_le_sum
  intro y _
  split <;>omega

theorem slice_zero :slice (a+1) d 0 r z (put i x)=cross a d r z i x:=by
  unfold slice cross
  rw [sum_digits]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro y _
  have E:Exact p 0 ((put l y:ℤ)-put i x) ↔ l≠i:=by
    simp only [Exact,pow_zero,one_dvd,true_and,zero_add,pow_one,←Int.modEq_iff_dvd,
      ←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,put_cast]
    exact not_congr eq_comm
  by_cases L:l=i
  · rw [ite_eq_right (fun v=>(E.mp v) L),ite_eq_right (fun v=>v.1 L)]
  rw [ite_eq_left (E.mpr L),wt_exact _ _ (by omega:0<a+1) (E.mpr L)]
  simp [L]

theorem start (H:Feasible p (a+1) n z) (P:Prefix p (a+1) d z)
    (B:¬Prefix p (a+1) (d+1) z):Peak p (a+1) 0 d z:=by
  refine ⟨Nat.succ_pos _,0,by simp,?_,?_⟩
  · simpa only [Prefix,Nat.sub_zero,pow_zero,one_mul,zero_add] using P
  simp only [Nat.sub_zero,pow_zero,one_mul,zero_add]
  intro s N
  obtain ⟨i,x,hx,M⟩:=halfHead H P B N
  exact ⟨put i x,put_lt i hx,by rwa [slice_zero,Nat.add_sub_cancel]⟩

theorem exact_scale (X:ℤ):
    Exact p (k+J) ((p:ℤ)^k*X) ↔ Exact p J X:=by
  have K:=pow_ne_zero k (Int.natCast_ne_zero.mpr (prime p).ne_zero)
  rw [Exact,Exact,add_assoc,pow_add _ k,pow_add _ k,Int.mul_dvd_mul_iff_left K,Int.mul_dvd_mul_iff_left K]

theorem slice_scale (I:Within p a D k z w u) (s:F) (d:ℕ) (X:x<p^(a+1)):
    p^k*slice (a+1) d J s w x≤slice (k+(a+1)) (D+d) (k+J) s z (u+p^k*x):=by
  let f₀ (y:ℕ):=u+p^k*y
  have inj:Function.Injective f₀:=fun _ _ h=>Nat.eq_of_mul_eq_mul_left
    (Nat.pow_pos (prime p).pos) (Nat.add_left_cancel h)
  have sub:(range (p^(a+1))).image f₀⊆range (p^(k+(a+1))):=by
    intro i hi
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hi
    exact mem_range.mpr (I.lt (mem_range.mp hy))
  unfold slice
  apply le_trans _ (sum_le_sum_of_subset sub)
  rw [sum_image inj.injOn,mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro y hy
  simp only [f₀,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,add_sub_add_left_eq_sub,←mul_sub]
  rw [I.2 x X y (mem_range.mp hy),add_comm D k,pow_add _ k,mul_assoc,scale_wt,scale_out]
  simp only [exact_scale,mul_ite,mul_zero]



theorem Peak.up (I:Within p a D k z w u) (R:Peak p (a+1) J d w):
    Peak p (k+(a+1)) (k+J) (D+d) z:=by
  obtain ⟨J₁,v,hv,V,T⟩:=R
  refine ⟨by omega,u+p^k*v,?_,?_⟩
  · rw [pow_add,add_comm]
    exact lt_of_lt_of_le (Nat.add_lt_add_left I.1 _) (by
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hv)
  rw [Nat.add_sub_add_left]
  have lt (x:ℕ) (X:x<p^(a+1-J)):v+p^J*x<p^(a+1):=by
    have B:p^(a+1)=p^J*p^(a+1-J):=by rw [←pow_add,Nat.add_sub_of_le J₁.le]
    rw [B,add_comm]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hv _) (by
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ X)
  have f₁ (x:ℕ):u+p^k*v+p^(k+J)*x=u+p^k*(v+p^J*x):=by rw [pow_add];ring
  refine ⟨?_,?_⟩
  · intro x hx y hy
    rw [f₁,f₁,I.2 _ (lt _ hx) _ (lt _ hy),show k+J+(D+d)=D+k+(J+d) by omega,pow_add _ (D+k)]
    exact mul_dvd_mul_left _ (V _ hx _ hy)
  intro s N
  obtain ⟨x,hx,L⟩:=T s N
  refine ⟨x,hx,?_⟩
  rw [f₁]
  rw [show k+(a+1)-1=k+a by omega,pow_add]
  rw [Nat.add_sub_cancel] at L
  apply le_trans (Nat.mul_le_mul_left (p^k) L)
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (slice_scale I s d (lt _ hx))

#print axioms start
#print axioms Peak.up

end Orders

end Depth

end Torus.Pencil.Arbor
