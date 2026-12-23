import TorusFiveShareBase
namespace Torus.Block.Share
open Digits Interleave Refine Pencil
variable {a b d m n k p q t j r l x y h:ℕ} {z:ℕ → ℤ}


variable {i o s:Slot q}

def headPt (l:ℕ) (i:Slot q) (t:ℕ) :Point :=
  ((basePt i).1,(basePt i).2+(q:ℤ)^2*↑(part q l i.2.val t))

theorem head_unique (hq:q.Prime) (hi:t < q*(q^l/2)) (hj:r < q*(q^l/2))
    (eq:(q:ℤ)^(2+l) ∣ (headPt l o r).2-(headPt l i t).2) : i=o:=by
  have E:(q:ℤ)^2 ∣ (basePt o).2-(basePt i).2:=by
    have d:=(pow_dvd_pow (q:ℤ) (by omega:2≤2+l)).trans eq
    convert dvd_sub d (dvd_mul_right ((q:ℤ)^2)
      ((↑(part q l o.2.val r):ℤ)-↑(part q l i.2.val t))) using 1
    simp only [headPt]
    ring
  obtain ⟨b,v⟩:=base_eq hq E
  have B:(basePt i).2=(basePt o).2:=by simp [basePt,component,bit,b,v]
  simp only [headPt,B,add_sub_add_left_eq_sub,←mul_sub] at eq
  have nz:(q:ℤ)≠0:=by exact_mod_cast hq.ne_zero
  rw [pow_add,Int.mul_dvd_mul_iff_left (pow_ne_zero _ nz),←Int.natCast_pow] at eq
  have a : part q l i.2.val t = part q l o.2.val r :=
    (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr eq)).eq_of_lt_of_lt (part_lt hi) (part_lt hj)
  apply base_unique hq E
  apply (split_tag (x:=i.2.val) (y:=o.2.val) hi hj ?_).1
  unfold tag Nat.ModEq
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,a]

theorem change_tile (l:ℕ) (i:Slot q) (t x:ℕ) (z:ℕ → ℤ) :
    tile q 1 2 (l+1) z (basePt i) (tag q l i.2.val t) x =
    tile q 1 (2+l) 1 z (headPt l i t) (t%q) x:=by
  simp only [tile,word,headPt,tag,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,pow_add,pow_one]
  congr 1
  ring

#print axioms head_unique
#print axioms change_tile
end Torus.Block.Share
