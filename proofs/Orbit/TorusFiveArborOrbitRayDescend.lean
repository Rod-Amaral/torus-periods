import TorusFiveArborOrbitRayCoarse

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type}  {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {V:Finset I}

theorem Calm.descend (hr:0<r) (ho:2<q) (H:Calm (r*q^k) V f) (a b:ℤ):
    loadAt (r*q^k) q V f a b % 2=loadAt r q V f a b % 2:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ,←mul_assoc] at H ⊢
    have hrq:=Nat.mul_pos hr (Nat.pow_pos (Tree.prime q).pos (n:=k))
    have:NeZero (r*q^k*q):=⟨(Nat.mul_pos hrq (Tree.prime q).pos).ne'⟩
    exact (H.step hrq ho a b).trans (ih (H.reduce (dvd_mul_right _ _)))

omit [Fact q.Prime] in
theorem loadAt_same (q:ℕ) (V:Finset I) (f:I→Point) {a a':ℤ} (e:a ≡ a' [ZMOD r]) (b:ℤ):
    loadAt r q V f a b=loadAt r q V f a' b:=by
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,joint]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun h=>h.trans e,fun h=>h.trans e.symm⟩

theorem Calm.same (hr:0<r) (ho:2<q) (H:Calm (r*q^k) V f) {a a':ℤ}
    (e:a ≡ a' [ZMOD r]) (b:ℤ):
    2∣loadAt (r*q^k) q V f a b+loadAt (r*q^k) q V f a' b:=by
  have B:=H.descend hr ho a b
  rw [loadAt_same q V f e] at B
  have :=H.descend hr ho a' b
  omega

variable [Fintype I]

def band (m q p:ℕ) (f:I→Point) (a b:ℤ):=
  (univ.filter (joint m q f a b)).image (projection p f)

variable [NeZero m] (H:Multi m n p d f)
include H
omit [Fact q.Prime]

theorem band_scan (q:ℕ) (a b:ℤ) (L:Focal p):
    (scan (band m q p f a b) L).card=loadAt m q (view univ f L) f a b:=by
  have D:Set.InjOn (projection p f) ↑(stripe f (a:ZMod m)):=
    card_image_iff.mp (H.rows _).2.1
  have B:(univ.filter (joint m q f a b))⊆stripe f (a:ZMod m):=by
    intro i hi
    exact mem_part.mpr ⟨mem_univ _,(ZMod.intCast_eq_intCast_iff ..).mpr (mem_filter.mp hi).2.1⟩
  rw [band,scan_size _ _ _ (card_image_of_injOn (D.mono B)),view_filter]
  rfl

end
end Torus.OrbitRay
