import TorusFiveArborOrderOutside
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

def LocalBound (p a J d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (u:ℕ):Prop:=
  ∀s:ZMod p,s≠0 → 2*exterior (a+1) d J s z u+p^(max J (a-d))≤p^a

def Node (p M J d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (u:ℕ):Prop:=
  J<M ∧ u<p^J ∧
    (∀x<p^(M-J),∀y<p^(M-J),(p:ℤ)^(J+d) ∣ z (u+p^J*y)-z (u+p^J*x)) ∧
    ∀s:ZMod p,s≠0 → ∃x<p^(M-J),p^(M-1)≤2*slice M d J s z (u+p^J*x)

theorem Node.peak (P:Node p M J d z u):Peak p M J d z:=⟨P.1,u,P.2⟩

theorem Node.bounds (odd:2<p) (H:Feasible p (a+1) n z) (P:Node p (a+1) J d z u):
    LocalBound p a J d z u ∧
      ∀s:ZMod p,s≠0 → ∃x<p^(a+1-J),
        p^a+p^(max J (a-d))≤2*slice (a+1) d J s z (u+p^J*x):=by
  obtain ⟨le,hu,G,T⟩:=P
  have B (s:F) (N:s≠0):∃x<p^(a+1-J),p^a+p^(max J (a-d))≤2*slice (a+1) d J s z (u+p^J*x):=by
    obtain ⟨x,hx,L⟩:=T s N
    rw [Nat.add_sub_cancel] at L
    exact ⟨x,hx,sliceRound odd H.lip (by omega) L⟩
  refine ⟨?_,B⟩
  intro s N
  obtain ⟨x,hx,L⟩:=B s N
  have E:(p:ℤ)^J∣(↑(u+p^J*x):ℤ)-u:=by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,add_sub_cancel_left]
    exact dvd_mul_right _ _
  have Z:=G 0 (Nat.pow_pos (prime p).pos) x hx
  rw [mul_zero,add_zero] at Z
  rw [unchanged E Z]
  have lt:u+p^J*x<p^(a+1):=by
    have B₁:p^(a+1)=p^J*p^(a+1-J):=by rw [←pow_add,Nat.add_sub_of_le le.le]
    rw [B₁,add_comm]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hu _) (by
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hx)
  have:=separate le |>.trans (load_any (d:=d) H.free lt N)
  omega

theorem Peak.localBound (odd:2<p) (H:Feasible p (a+1) n z) (P:Peak p (a+1) J d z):
    ∃v<p^J,(∀x<p^(a+1-J),∀y<p^(a+1-J),(p:ℤ)^(J+d) ∣ z (v+p^J*y)-z (v+p^J*x)) ∧
      LocalBound p a J d z v ∧
      ∀s:ZMod p,s≠0 → ∃x<p^(a+1-J),
        p^a+p^(max J (a-d))≤2*slice (a+1) d J s z (v+p^J*x):=by
  obtain ⟨le,u,hu,G,T⟩:=P
  exact ⟨u,hu,G,Node.bounds (u:=u) (J:=J) odd H ⟨le,hu,G,T⟩⟩

theorem leading {X:ℤ} (E:Exact p J X):
    ∃w:ℤ,X=(p:ℤ)^J*w ∧ (w:F)≠0:=by
  obtain ⟨w,W⟩:=E.1
  refine ⟨w,W,?_⟩
  intro K
  have U:=(ZMod.intCast_zmod_eq_zero_iff_dvd w p).mp K
  apply E.2
  rw [W,pow_succ]
  exact mul_dvd_mul_left _ U

theorem slopeExists {X Z:ℤ} (E:Exact p J X) (T:Exact p (J+d) Z):
    ∃s:F,s≠0 ∧ matchAt p d J s X Z:=by
  obtain ⟨w,W,Q⟩:=leading E
  obtain ⟨v,V,L⟩:=leading T
  refine ⟨v/w,div_ne_zero L Q,?_⟩
  rw [matchAt,W,V,show J+1+d=J+d+1 by omega,pow_succ]
  rw [show (p:ℤ)^d*(↑((v/w:F).val):ℤ)*((p:ℤ)^J*w)=(p:ℤ)^(J+d)*((↑((v/w:F).val):ℤ)*w)
    by rw [pow_add];ring]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ Q).symm

#print axioms Peak.localBound
#print axioms slopeExists

end Orders

end Depth

end Torus.Pencil.Arbor
