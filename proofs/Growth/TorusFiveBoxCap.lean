import TorusFiveBoxCascade
namespace Torus.Refine
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}


theorem initial (hx:x<m) (hy:y<m) : Near m 1 1 x y := by
  constructor
  · simp [band,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy]
  simp [Nat.ModEq,Nat.mod_one]

abbrev Slot (m:ℕ) := Fin 2 × Fin m

variable {i o s : Slot m}

def bit (i:Slot m) : ℤ := i.1.val

theorem col_diff (io:i≠o) (h:bit i=bit o) : i.2.val≠o.2.val:=by
  intro e
  apply io
  unfold bit at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext e)

theorem one_row (hm:0<m) (io:i≠o) (is':i≠s) (os:o≠s)
    (pay:(m:ℤ) ∣ area i.2.val o.2.val s.2.val (bit i) (bit o) (bit s)) :
    bit i=bit o ∧ bit i=bit s:=by
  have B (z:Slot m) : 0≤bit z ∧ bit z≤(1:ℤ)*↑(1:ℕ):=by
    simp only [bit,Nat.cast_one,mul_one]
    omega
  have A:=exact_area hm (by decide) (by decide) (Nat.coprime_one_left m)
    (initial i.2.isLt o.2.isLt) (initial i.2.isLt s.2.isLt)
    (B i).1 (B o).1 (B s).1 (B i).2 (B o).2 (B s).2 pay
  unfold area at A
  have p:bit i=bit o ∨ bit i=bit s ∨ bit o=bit s:=by unfold bit;omega
  rcases p with h|h|h
  · have c:=col_diff io h
    rw [←h,sub_self,zero_mul,sub_zero] at A
    exact ⟨h,(sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_left (by omega))).symm⟩
  · have c:=col_diff is' h
    rw [←h,sub_self,mul_zero,zero_sub,neg_eq_zero] at A
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_right (by omega))).symm,h⟩
  have c:=col_diff os h
  rw [←h] at A
  have E: ((o.2.val:ℤ)-s.2.val)*(bit o-bit i)=0:=by linear_combination A
  have t:bit i=bit o:=(sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (by omega))).symm
  exact ⟨t,t.trans h⟩

theorem full (hm:0<m) (h:Clear m 1 1 n) : HasCap m (m^(n+1)) (2*m):=by
  obtain ⟨f,safe⟩:=h
  let e := (Fintype.equivFinOfCardEq (α:=Slot m) (n:=2*m) (by simp [Slot])).symm
  let pt (i:Slot m):=component m i.2.val (bit i) (f i.2.val)
  suffices v: ∀ {i o s:Slot m}, i≠o → i≠s → o≠s → ¬Line m (m^(n+1)) (pt i) (pt o) (pt s) from
    ⟨fun i=>pt (e i),fun _ _ _ a b c => v (e.injective.ne a) (e.injective.ne b) (e.injective.ne c)⟩
  intro i o s io is' os L
  have bad:Flat (↑m) ((m:ℤ)^(n+1)) (pt i) (pt o) (pt s):=by
    obtain ⟨d,e,l,q,x,y,z,w⟩ := L
    rw [Int.natCast_pow] at y w
    exact ⟨d*l,d*q,e*l,e*q,x.symm,y.symm,z.symm,w.symm,by ring⟩
  obtain ⟨a,b⟩:=one_row hm io is' os (take_digit bad)
  exact safe i.2.isLt o.2.isLt s.2.isLt (col_diff io a) (col_diff is' b)
    (col_diff os (a.symm.trans b)) (initial i.2.isLt o.2.isLt) (initial i.2.isLt s.2.isLt)
    (strip_digit hm bad a b)

#print axioms full
end Torus.Refine
