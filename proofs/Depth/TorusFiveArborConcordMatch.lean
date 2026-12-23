import TorusFiveArborLevelImproved
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p

def Match (p m d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (i l:ZMod p):Prop:=
  ∀x<p^m,∀y<p^m,(p:ℤ)^d∣z (put l y)-z (put i x)

def Paint (p m d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (i l:ZMod p) (f g:ℕ→ZMod p):Prop:=
  ∀x<p^m,∀y<p^m,z (put l y)-z (put i x) ≡
    (p:ℤ)^d*((g y).val-(f x).val:ℤ) [ZMOD (p:ℤ)^(d+1)]

theorem Match.paint (H:Match p m d z i l):∃f g,Paint p m d z i l f g:=by
  let v:=z (put i 0)
  let X (j:F) (x:ℕ):=(z (put j x)-v)/(p:ℤ)^d
  have P:=Nat.pow_pos (prime p).pos (n:=m)
  refine ⟨fun x=>(X i x:F),fun x=>(X l x:F),?_⟩
  intro x hx y hy
  have E:(p:ℤ)^d∣z (put i x)-v:=by
    have :=dvd_sub (H 0 P y hy) (H x hx y hy)
    rwa [sub_sub_sub_cancel_left] at this
  have T:(p:ℤ)^d*X i x=z (put i x)-v:=Int.mul_ediv_cancel' E
  have U:(p:ℤ)^d*X l y=z (put l y)-v:=Int.mul_ediv_cancel' (H 0 P y hy)
  rw [show z (put l y)-z (put i x)=(p:ℤ)^d*(X l y-X i x) by rw [mul_sub,U,T];ring,pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp

theorem Paint.flip (H:Paint p m d z i l f g):Paint p m d z l i g f:=by
  intro y hy x hx
  have K:=(H x hx y hy).neg
  rwa [neg_sub,←mul_neg,neg_sub] at K

theorem Paint.tint (H:Paint p m (t+1) z i l f g) (L:Lip p z):
    Tint p m t (child z i) f:=by
  intro x hx y hy
  have T:=(H x hx 0 (Nat.pow_pos (prime p).pos)).sub (H y hy 0 (Nat.pow_pos (prime p).pos))
  rw [sub_sub_sub_cancel_left,←mul_sub,sub_sub_sub_cancel_left,dy L,
    pow_succ' _ (t+1),pow_succ' _ t,mul_assoc] at T
  rw [pow_succ' _ t]
  exact Int.ModEq.mul_left_cancel' (Int.natCast_ne_zero.mpr (prime p).ne_zero) T

theorem Paint.raise (H:Paint p m d z i l f g)
    (E:∀x<p^m,∀y<p^m,f x=g y):Match p m (d+1) z i l:=by
  intro x hx y hy
  have K:=H x hx y hy
  rw [E x hx y hy,sub_self,mul_zero] at K
  exact K.dvd_iff.mpr (dvd_zero _)
end Torus.Pencil.Arbor.Depth
