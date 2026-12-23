import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy

theorem Shut.equal (S:Shut p (a+1) d z f A) (L:Lip p z)
    (li:l≠i) (X:x<p^(a+1)) (Y:y<p^(a+1)) (C:f (put i x)=A) (B:f (put l y)=A):
    (p:ℤ)^(d+1)∣z (put l y)-z (put i x):=by
  obtain ⟨q,Q⟩:=(S 1 one_ne_zero).same _ (put_lt i X) _ (put_lt l Y) C B
  by_contra N
  have E:(q:F)≠0:=by
    intro W
    apply N
    rw [Q,pow_succ]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd q p).mp W)
  let r:F := (q:F)/(l-i)
  have R:r≠0:=div_ne_zero E (sub_ne_zero.mpr li)
  apply no_match li Y ((S r R).interior L X C).1
  rw [matchAt,Q,show 0+1+d=d+1 by omega,mul_assoc,pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

theorem Shut.pass (S:Shut p (a+1) d z f A) (L:Lip p z)
    (li:l≠i) (Y:y<p^(a+1)) (B:f (put l y)=A):
    Shut p a d (child z i) (f ∘ put i) A:=by
  intro r R
  constructor
  · intro x X w W C E
    have Q:=dvd_sub (S.equal L li X Y C B) (S.equal L li W Y E B)
    rw [sub_sub_sub_cancel_left,dy L,pow_succ'] at Q
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp Q
  intro x X C
  exact ((S r R).interior L X C).2

def OpenLevels (p a t D:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (A:ZMod p):Prop:=
  ∀d:ℕ,t<d → d<D → RoomAt p a d z f A

def Locked (p a t D:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (A:ZMod p):Prop:=
  OpenLevels p a t D z f A ∧ ∃d:ℕ,t<d ∧ d<D ∧ Shut p a d z f A

theorem OpenLevels.step (U:OpenLevels p (a+1) (t+1) D z f A)
    (H:Feasible p (a+2) n z) (T:Tint p (a+2) (t+1) z f)
    (B:Beyond p (a+1) f i A):OpenLevels p a t D (child z i) (f ∘ put i) A:=by
  rintro d L K
  by_cases W:d=t+1
  · subst d
    obtain ⟨l,li,y,Y,E⟩:=B
    exact T.open_at H li Y E
  exact (U d (by omega) K).down H.lip i

theorem OpenLevels.lock (U:OpenLevels p (a+1) (t+1) D z f A)
    (H:Feasible p (a+2) n z) (T:Tint p (a+2) (t+1) z f) (small:t+1<D)
    (miss:∀l:F,l≠i → ∀y<p^(a+1),f (put l y)≠A):
    Locked p a t D (child z i) (f ∘ put i) A:=by
  have W:i+1≠i:=by simp
  have P:=Nat.pow_pos (prime p).pos (n:=a+1)
  exact ⟨U.step H T ⟨_,W,0,P,miss _ W 0 P⟩,t+1,by omega,small,close_child H T miss⟩
end Torus.Pencil.Arbor.Depth
