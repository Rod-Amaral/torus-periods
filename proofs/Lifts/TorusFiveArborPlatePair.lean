import TorusFiveArborPlateCosts
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

namespace Plate
open Torus.Tree
variable {i j l x y:ι} {S T U V:Finset ι} {α β γ μ ν ξ:ZMod 3} {f:ι→Point}

structure LocalPair (F G:ι→ℤ) (i j:ι):Prop where
  col:residue F i=residue F j
  tag:residue G i=residue G j
  apart:depth F i≠depth F j

def direction (F G:ι→ℤ) (i j:ι):ZMod 3:=
  (residue (reduced G) j-residue (reduced G) i)/(residue (reduced F) j-residue (reduced F) i)

theorem LocalPair.ne (D:LocalPair F G i j):i≠j:=fun L=>D.apart (by rw [L])

theorem LocalPair.rev (D:LocalPair F G i j):LocalPair F G j i:=
  ⟨D.col.symm,D.tag.symm,D.apart.symm⟩

theorem rev_dir (F G:ι→ℤ) (i j:ι):direction F G j i=direction F G i j:=by
  unfold direction
  rw [←neg_sub (residue (reduced G) j),←neg_sub (residue (reduced F) j),neg_div_neg_eq]

theorem on_anchor {T:ℤ} (Q:G j-G i≡(F j-F i)*T [ZMOD (3:ℤ)^2]):
    On 3 2 F G j T (G i-T*F i):=by
  unfold On
  rw [Nat.cast_ofNat]
  convert Q.add_right (G i) using 1 <;>ring

theorem LocalPair.relate (D:LocalPair F G i j) {T:ℤ} (K:(T:ZMod 3)=direction F G i j):
    On 3 2 F G j T (G i-T*F i):=by
  have B:residue (reduced F) j-residue (reduced F) i≠0:=by
    intro W
    apply D.apart
    rw [depth_eq,reduced_eq D.col]
    have V:=residue_eq.mp (sub_eq_zero.mp W).symm
    rw [show (9:ℤ)=3*3 by decide]
    exact mul_dvd_mul_left _ V
  have R:reduced G j-reduced G i≡(reduced F j-reduced F i)*T [ZMOD ((3:ℕ):ℤ)]:=by
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_sub,Int.cast_sub,K,mul_comm]
    exact (div_mul_cancel₀ _ B).symm
  apply on_anchor
  rw [reduced_eq D.col,reduced_eq D.tag,mul_assoc,sq]
  exact R.mul_left'

theorem self_on (i:ι) (T:ℤ) (F G:ι→ℤ):On 3 2 F G i T (G i-T*F i):=by
  simp [On]

theorem LocalPair.ban (C:Clear 3 2 F G E) (I:i∈E) (J:j∈E)
    (D:LocalPair F G i j) (U:u∈E) (M:residue F i≠residue F u) (R:direction F G i j=α):
    residue G u≠residue G i+α*(residue F u-residue F i):=by
  intro L
  have V:¬((3:ℕ):ℤ)∣F u-F i:=mt residue_eq.mpr M
  have P:G u-G i≡(F u-F i)*α.val [ZMOD ((3:ℕ):ℤ)^1]:=by
    rw [pow_one,←ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,
      Int.cast_natCast,ZMod.natCast_zmod_val]
    change residue G u-residue G i=(residue F u-residue F i)*α
    rw [L];ring
  obtain ⟨v,W⟩:=Rays.solve V P 1
  let T:ℤ:=α.val+3*(v.val:ℤ)
  have Q:(T:ZMod 3)=direction F G i j:=by simp [T,R,show (3:ZMod 3)=0 by decide]
  apply C _ I _ J _ U D.ne (fun Z=>M (by rw [Z])) (fun Z=>M (D.col.trans (by rw [Z])))
    T _ (self_on i T F G) (D.relate Q)
  rw [pow_one] at W
  exact on_anchor W

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
