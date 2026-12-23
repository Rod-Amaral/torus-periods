import TorusFiveArborDuetCompare
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

theorem Small.join (U:Small (a+1) d q z f A) (H:Lip 3 z) (L:l≠i)
    (X:x<3^(a+1)) (Y:y<3^(a+1)) (I:f (put i x)=A) (J:f (put l y)=A)
    (big:4*q<groupSize 3 (a+1) (f ∘ put i) A) (mid:q<groupSize 3 (a+1) (f ∘ put l) A):
    Related d z (put i x) (put l y):=by
  by_contra Z
  obtain ⟨r,R,V⟩:=U.ratio L X Y I J Z
  apply mid.not_ge
  apply le_trans _ (U.hits H X I R l)
  apply card_le_card
  intro w W
  obtain ⟨K,C⟩:=mem_filter.mp W
  have B:=U.common H L Y (mem_range.mp K) J C big
  refine mem_filter.mpr ⟨K,L,?_⟩
  rw [matchAt,show 0+1+d=d+1 by omega] at V ⊢
  have E:z (put l y)≡z (put l w) [ZMOD (3:ℤ)^(d+1)]:=Int.modEq_iff_dvd.mpr B
  apply ((E.symm.sub_right _).trans V).trans
  rw [mul_assoc,mul_assoc,pow_succ]
  apply Int.ModEq.mul_left'
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast]

theorem Small.pass (U:Small (a+1) d q z f A) (H:Lip 3 z) (L:l≠i)
    (big:4*q<groupSize 3 (a+1) (f ∘ put i) A) (mid:q<groupSize 3 (a+1) (f ∘ put l) A):
    Small a d (q/3) (child z i) (f ∘ put i) A:=by
  obtain ⟨y,Y⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le q) mid)
  obtain ⟨K,C⟩:=mem_filter.mp Y
  constructor
  · intro x X I w W M
    have V:=U.join H L X (mem_range.mp K) I C big mid
    have Z:=U.join H L W (mem_range.mp K) M C big mid
    unfold Related at V Z
    have Q:=dvd_sub V Z
    rw [sub_sub_sub_cancel_left,dy H,pow_succ'] at Q
    exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp Q
  intro x X I r R
  have K₁:=U.bound _ (put_lt i X) I r R
  rw [load_step H] at K₁
  omega

theorem Small.solid (U:Small a d q z f A) (E:Barren 3 D k a n z) (P:d<D)
    (V:∀u,d<u → u<D → RoomAt 3 a u z f A) (S:Solid 3 (a+1) f A)
    (J:2*q<3^a):False:=by
  have L:Prefix 3 (a+1) d z:=fun _ X _ Y=>U.agree _ X (S _ X) _ Y (S _ Y)
  apply E.reject (t:=d) (k:=D-(d+1)) (by omega) L (r:=1) one_ne_zero
  · apply L.gap E.good.lip
    intro x X
    have :=U.bound x X (S _ X) 1 one_ne_zero
    omega
  intro v W
  exact (V _ (by omega) (by omega)).fill S
end Torus.Pencil.Arbor.Depth.Duet
