import TorusFiveArborSixthAll
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Sixth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

structure Sheet (z:ℕ→ℤ) (p:ℤ) (i r:T):Prop extends Cell z i where
  nr:r≠0
  same4:∀x<3^4,z (put i x)≡p [ZMOD (3:ℤ)^4]
  hold:∀x<3^4,load 5 4 r z (put i x)≤27

theorem Sheet.slice (D:Sheet z p i r):Slice (trim 4 z i) r:=by
  refine ⟨D.first,?_,D.nr,?_⟩
  · rintro ⟨a,b,N⟩
    have Z:0<3^3:=by decide
    exact N ((D.same _ _).mp ((D.same4 _ (put_lt a Z)).trans (D.same4 _ (put_lt b Z)).symm))
  intro x hx
  have P:=D.hold x hx
  rw [D.flow hx 2] at P
  omega

abbrev labels (z:ℕ→ℤ) (p:ℤ) (i r a b:T):T:=mark z p 4 r i (pt3 a b 0)

variable {a₁ a₂ b₁ b₂:ZMod 3}

theorem Sheet.link (D:Sheet z p i r) (a₁ a₂ b₁ b₂:T) (hx:x<3^2) (hy:y<3^2):
    mark z p 4 r i (pt3 a₁ b₁ x)=mark z p 4 r i (pt3 a₂ b₂ y) ↔
      color (trim 4 z i) a₁ b₁=color (trim 4 z i) a₂ b₂:=by
  have A:=put_lt a₁ (put_lt b₁ hx)
  have B:=put_lt a₂ (put_lt b₂ hy)
  rw [mark_same (D.same4 _ A) (D.same4 _ B),Int.modEq_iff_dvd,D.diff A B,
    show (3:ℤ)^(4+1)=3^3*3^2 by decide,Int.mul_dvd_mul_iff_left (by decide:(3:ℤ)^3≠0),
    ←Int.modEq_iff_dvd]
  have E:root 3 (trim 4 z i) a₁=root 3 (trim 4 z i) a₂:=
    Classical.byContradiction fun e=>D.slice.flat ⟨a₁,a₂,e⟩
  rw [digit_div D.first.lip a₁,digit_div D.first.lip a₂,E,Int.modEq_iff_dvd,
    add_sub_add_left_eq_sub,←mul_sub,Nat.cast_ofNat,sq,Int.mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0),
    ←Int.modEq_iff_dvd,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3,
    residue (Lip.sub D.first.lip a₁),residue (Lip.sub D.first.lip a₂)]
  rfl

theorem Sheet.labelEq (D:Sheet z p i r) (a₁ a₂ b₁ b₂:T):
    labels z p i r a₁ b₁=labels z p i r a₂ b₂ ↔
      color (trim 4 z i) a₁ b₁=color (trim 4 z i) a₂ b₂:=
  D.link _ _ _ _ (by decide) (by decide)

theorem Sheet.stable (D:Sheet z p i r) (k m:T) (hx:x<3^2):
    mark z p 4 r i (pt3 k m x)=labels z p i r k m:=
  (D.link k k m m hx (by decide)).mpr rfl

theorem Sheet.live (D:Sheet z p i r) (k:T):Active (labels z p i r k):=by
  obtain ⟨a,b,N⟩:=D.slice.active k
  exact ⟨a,b,fun e=>N ((D.labelEq k k a b).mp e)⟩

#print axioms Sheet.live

end Sixth

end Torus.Pencil.Trio.Reach
