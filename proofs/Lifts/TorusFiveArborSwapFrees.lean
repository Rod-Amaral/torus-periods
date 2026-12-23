import TorusFiveArborSwapRotate
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

def undo (p d:ℕ) (q:ZMod p) (z:ℕ→ℤ) (x:ℕ):ℤ:=z x+(p:ℤ)^d*q.val*x

omit [Fact p.Prime] in
theorem unshear (q:ZMod p) (H:Feasible p m (m+d+1) z):
    Feasible p m (m+d+1) (undo p d q z):=by
  constructor
  · intro j x y D
    unfold undo
    rw [add_sub_add_comm,←mul_sub]
    exact dvd_add (H.lip D) (dvd_mul_of_dvd_right D _)
  intro i hi j hj k hk ij ik jk
  rintro ⟨r,l,t,u,rx,ry,sx,sy⟩
  have move (x:ℕ) (b:ℤ) (hx:(x:ℤ)-i ≡ b*t [ZMOD (p^m:ℕ)])
      (hy:(p:ℤ)*(undo p d q z x)-p*(undo p d q z i) ≡ b*u [ZMOD (p^(m+d+1):ℕ)]):
      (p:ℤ)*z x-p*z i ≡ b*(u-p^(d+1)*q.val*t) [ZMOD (p^(m+d+1):ℕ)]:=by
    have e:(p:ℤ)^(d+1)*(x-i) ≡ (p:ℤ)^(d+1)*(b*t) [ZMOD (p^(m+d+1):ℕ)]:=by
      rw [Nat.cast_pow] at hx ⊢
      rw [show m+d+1=d+1+m by omega,pow_add _ (d+1)]
      exact hx.mul_left'
    unfold undo at hy
    convert hy.sub (e.mul_right (q.val:ℤ)) using 1 <;> rw [pow_succ] <;> ring
  exact H.free _ hi _ hj _ hk ij ik jk
    ⟨r,l,t,u-p^(d+1)*q.val*t,rx,move _ _ rx ry,sx,move _ _ sx sy⟩

def Frees (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (q:ZMod p):Prop:=
  ∃w,Low p a d z w ∧ Feasible p (a+1) (a+1+(d+1)) w ∧
    ∀i<p^(a+1),load (a+1) d q w i=0

theorem frees_iff (q:ZMod p):Frees p a d z q ↔ Possible p a d (translate p d q z):=by
  constructor
  · rintro ⟨w,P,H,L⟩
    rw [←Nat.add_assoc] at H
    have K:=Torus.Chain.shear (a:=a+1) (d:=d) H q
    rw [Nat.add_assoc (a+1) d 1] at K
    refine ⟨_,?_,K,(short_iff _).mpr ?_⟩
    · intro i X
      exact (P _ X).sub (Int.ModEq.refl _)
    intro i X
    rw [shear_load]
    exact L i X
  rintro ⟨w,P,H,T⟩
  rw [←Nat.add_assoc] at H
  have K:=unshear (m:=a+1) (d:=d) q H
  rw [Nat.add_assoc (a+1) d 1] at K
  refine ⟨_,?_,K,?_⟩
  · intro i X
    have A:=(P i X).add (Int.ModEq.refl ((p:ℤ)^d*q.val*i))
    simpa only [translate,sub_add_cancel,undo] using A
  intro i X
  rw [←shear_load,show translate p d q (undo p d q w)=w by funext j;simp [translate,undo]]
  exact (short_iff w).mp T _ X

theorem criterion (D:0<d) (H:Feasible 3 (a+1) (a+1+(d+1)) z) (q:ZMod 3):
    Frees 3 a d z q ↔ Omits 3 a d z q ∧ Small 3 a d z ∧ Single 3 a d z:=
  (frees_iff q).trans (decide_at D H q)

end Switch

end Torus.Compression.Repair.Prune
