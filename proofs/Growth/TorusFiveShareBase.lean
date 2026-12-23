import TorusFiveShareTag
namespace Torus.Block.Share
open Digits Interleave Refine Pencil
variable {a b d m n k p q t j r l x y h:ℕ} {z:ℕ → ℤ}


variable {i o s:Slot q}

def basePt (i:Slot q) := component q i.2.val (bit i) (↑(i.2.val^2%q))

theorem avoid (hp:q.Prime) {w:ℕ}
    (e:(q:ℤ) ∣ area x y w ↑(x^2%q) ↑(y^2%q) ↑(w^2%q)) :
    x≡y [MOD q] ∨ x≡w [MOD q] ∨ y≡w [MOD q] := by
  let : Fact q.Prime:=⟨hp⟩
  have E: (↑(area x y w ↑(x^2%q) ↑(y^2%q) ↑(w^2%q)):ZMod q)=0:=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr e
  simp only [area,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_mod,Nat.cast_pow] at E
  have prod: ((x:ZMod q)-y)*(x-w)*(y-w)=0:=by linear_combination -E
  simp only [mul_eq_zero,sub_eq_zero,ZMod.natCast_eq_natCast_iff] at prod
  exact or_assoc.mp prod

theorem base_cap (hq:q.Prime) (io:i≠o) (is':i≠s) (os:o≠s) :
    ¬Line (q^1) (q^2) (basePt i) (basePt o) (basePt s):=by
  intro L
  rw [pow_one] at L
  have bad:Flat (↑q) ((q:ℤ)^(1+1)) (basePt i) (basePt o) (basePt s):=by
    obtain ⟨d,e,l,t,x,y,z,w⟩ := L
    rw [Int.natCast_pow] at y w
    exact ⟨d*l,d*t,e*l,e*t,x.symm,y.symm,z.symm,w.symm,by ring⟩
  obtain ⟨a,b⟩:=one_row hq.pos io is' os (take_digit bad)
  have f:=strip_digit hq.pos bad a b
  have pay: (q:ℤ)∣area i.2.val o.2.val s.2.val ↑(i.2.val^2%q) ↑(o.2.val^2%q) ↑(s.2.val^2%q):=by
    apply take_digit (n:=0) (X:=0) (Y:=0) (Z:=0)
    simpa [component] using f
  rcases avoid hq pay with u|u|u
  · exact col_diff io a (u.eq_of_lt_of_lt i.2.isLt o.2.isLt)
  · exact col_diff is' b (u.eq_of_lt_of_lt i.2.isLt s.2.isLt)
  exact col_diff os (a.symm.trans b) (u.eq_of_lt_of_lt o.2.isLt s.2.isLt)

theorem base_eq (hq:q.Prime) (eq:(q:ℤ)^2 ∣ (basePt o).2-(basePt i).2)
    : i.1.val=o.1.val ∧ i.2.val^2%q=o.2.val^2%q:=by
  have nz: (q:ℤ)≠0:=by exact_mod_cast hq.ne_zero
  have e : bit i ≡ bit o [ZMOD q]:=
    low.symm.trans ((Int.modEq_iff_dvd.mpr ((dvd_pow_self _ (by decide:2≠0)).trans eq)).trans low)
  unfold bit at e
  have b := (Int.natCast_modEq_iff.mp e).eq_of_lt_of_lt (i.1.isLt.trans_le hq.two_le)
    (o.1.isLt.trans_le hq.two_le)
  simp only [basePt,component,bit,b,add_sub_add_left_eq_sub,←mul_sub] at eq
  rw [sq,Int.mul_dvd_mul_iff_left nz] at eq
  have v: i.2.val^2%q=o.2.val^2%q:=(Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr eq)).eq_of_lt_of_lt
    (Nat.mod_lt _ hq.pos) (Nat.mod_lt _ hq.pos)
  exact ⟨b,v⟩

theorem base_unique (hq:q.Prime) (eq:(q:ℤ)^2 ∣ (basePt o).2-(basePt i).2)
    (sg:sign q i.2.val = sign q o.2.val) : i=o:=by
  obtain ⟨b,v⟩:=base_eq hq eq
  have u: paintQ q i.2.val=paintQ q o.2.val:=by
    unfold sign at sg
    rw [paintQ,paintQ,v]
    split_ifs at * <;> omega
  exact Prod.ext (Fin.ext b) (Fin.ext ((paint_lock hq u).eq_of_lt_of_lt i.2.isLt o.2.isLt))

#print axioms base_cap
#print axioms base_unique
end Torus.Block.Share
