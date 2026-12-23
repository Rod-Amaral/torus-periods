import TorusFiveArborOrderEnd
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks Torus.Chain
omit [Fact p.Prime] in
theorem Horizontal.up (I:Within p a D k z w u) (R:Horizontal p (a+1) J d w)
    (J₁:J<a+1):Horizontal p (k+(a+1)) (k+J) (D+d) z:=by
  obtain ⟨v,hv,V⟩:=R
  refine ⟨u+p^k*v,?_,?_⟩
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
  intro x hx y hy
  rw [f₁,f₁,I.2 _ (lt _ hx) _ (lt _ hy),show k+J+(D+d)=D+k+(J+d) by omega,pow_add _ (D+k)]
  exact mul_dvd_mul_left _ (V _ hx _ hy)

structure Routing (p M L:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (g:ℕ→ℕ):Prop where
  bound:∀J<M,g J≤L
  peak:∀J<M,g J<L → Peak p M J (g J) z
  last:∀J<M,g J=L → M≤J+2 ∧ Horizontal p M J L z
  blocks:∀J K,J<K → K<M → g J+J=g K+K ∨ g J<g K

theorem Routing.regular (R:Routing p M L z g) (S:Short p M L z):
    Allocation p M (M+L) z g:=by
  have B (J:ℕ) (U:J<M):g J<L:=(R.bound J U).lt_of_ne (fun E=>(R.last J U E).2.long U S)
  exact ⟨fun J U=>by have:=B _ U;omega,fun J U=>R.peak J U (B _ U),R.blocks⟩

theorem Routing.extend (R:Routing p (a+1) d w g) (I:Within p a (t+1) k z w u)
    (kt:k≤t+1) (early:∀J<k,Peak p (k+(a+1)) J (t-J) z):
    Routing p (k+(a+1)) (t+1+d) z (join k t g):=by
  constructor
  · intro J H
    unfold join
    split
    · omega
    have:=R.bound (J-k) (by omega)
    omega
  · intro J H q
    unfold join at q ⊢
    split at q
    next U=>rw [ite_eq_left U];exact early _ U
    next U=>
      rw [ite_eq_right U]
      have B:=(R.peak (J-k) (by omega) (by omega)).up I
      rwa [show k+(J-k)=J by omega] at B
  · intro J H q
    unfold join at q
    split at q
    · omega
    obtain ⟨le,V⟩:=R.last (J-k) (by omega) (by omega)
    refine ⟨by omega,?_⟩
    have B:=V.up I (by omega)
    rwa [show k+(J-k)=J by omega] at B
  intro J K A B
  unfold join
  split
  · split <;>omega
  next ne=>
    rw [ite_eq_right (by omega:¬K<k)]
    have:=R.blocks (J-k) (K-k) (by omega) (by omega)
    omega

#print axioms Routing.extend
#print axioms Routing.regular

end Orders

end Depth

end Torus.Pencil.Arbor
