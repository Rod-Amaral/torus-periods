import TorusFiveArborWindowSplit
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

def Same (p a:ℕ) (V:Finset ι) (Y Z:ι→ℤ):Prop:=
  ∀i∈V,Y i ≡ Z i [ZMOD (p^a:ℕ)]

omit [Fact p.Prime] in
theorem Same.sub (H:Same p a V Y Z) (k:ℕ) (K:k≤a):Same p k V Y Z:=
  fun i h=>(H i h).of_dvd (Int.ofNat_dvd.mpr (pow_dvd_pow p K))

omit [Fact p.Prime] in
theorem Same.digit_eq (H:Same p a V Y Z) (ha:0<a) (hi:i∈V):
    digit p Y i=digit p Z i:=by
  apply (ZMod.intCast_eq_intCast_iff ..).mpr
  simpa only [pow_one] using H.sub 1 ha i hi

omit [Fact p.Prime] in
theorem Same.branch_eq (H:Same p a V Y Z) (ha:0<a) (r:ZMod p):
    child p V Y r=child p V Z r:=by
  apply filter_congr
  intro i hi
  rw [H.digit_eq ha hi]

theorem Same.desc (H:Same p (a+1) V Y Z) (r:ZMod p):
    Same p a (child p V Y r) (tail p Y) (tail p Z):=by
  intro i hi
  have K:=(mem_filter.mp hi).1
  have B:=H i K
  rw [restore p Y i,restore p Z i,H.digit_eq (Nat.succ_pos a) K,pow_succ',Nat.cast_mul] at B
  exact Int.ModEq.mul_left_cancel' (Int.natCast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)
    (Int.ModEq.add_left_cancel' _ B)

omit [Fact p.Prime] in
theorem Safe.transfer (G:Safe p a b X Y E V) (H:Same p b V Y Z):Safe p a b X Z E V:=by
  intro i hi j hj l hl e L
  exact G _ hi _ hj _ hl e (line_congr (A:=(X i,Z i)) (B:=(X j,Z j)) (C:=(X l,Z l))
    (Int.ModEq.refl _) (H _ hi).symm
    (Int.ModEq.refl _) (H _ hj).symm (Int.ModEq.refl _) (H _ hl).symm L)

omit [Fact p.Prime] in
theorem Cross.transfer (G:Cross p a b X Y E V) (ha:0<a) (H:Same p a V Y Z):
    Cross p a b X Z E V:=by
  intro i hi j hj l hl e D L
  have A:=H.sub (min a b) (min_le_left _ _)
  rw [apart_iff,←H.digit_eq ha hj,←H.digit_eq ha hi,←H.digit_eq ha hl,←apart_iff] at D
  exact G _ hi _ hj _ hl e D (line_congr (A:=(X i,Z i)) (B:=(X j,Z j)) (C:=(X l,Z l))
    (Int.ModEq.refl _) (A _ hi).symm
    (Int.ModEq.refl _) (A _ hj).symm (Int.ModEq.refl _) (A _ hl).symm L)

def pack (p:ℕ) (Y:ι→ℤ) (W:ZMod p→ι→ℤ) (i:ι):ℤ:=
  (digit p Y i).val+(p:ℤ)*W (digit p Y i) i

variable {W:ZMod p→ι→ℤ} {r:ZMod p}

theorem close (T:∀r,Same p a (child p V Y r) (tail p Y) (W r)):
    Same p (a+1) V Y (pack p Y W):=by
  intro i hi
  have R:=T (digit p Y i) i (mem_filter.mpr ⟨hi,rfl⟩)
  rw [restore p Y i,pack,pow_succ',Nat.cast_mul]
  exact R.mul_left'.add_left _

theorem pack_tail (hi:i∈child p V Y r):tail p (pack p Y W) i=W r i:=by
  have N:digit p Y i=r:=(mem_filter.mp hi).2
  rw [tail,pack,N,Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (Fact.out:p.Prime).ne_zero),
    Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast r.val_lt),zero_add]

#print axioms Same.desc
#print axioms close
#print axioms pack_tail

end Torus.Branch
