import TorusFiveQuadPair
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}
variable {i m o:Group a p}

abbrev chip (t k:ℕ) (i:Group a p):=piece (2*k) 2 (vertical t i)

theorem chip_link (cop:Nat.Coprime 6 p) (e:chip t k i=chip t k m)
    (ne:chip t k i≠chip t k o)
    (d:(p:ℤ)∣area (col i) (col m) (col o) (chip t k i) (chip t k m) (chip t k o)) :
    col i=col m:=by
  simp only [area,←e,sub_self,zero_mul,sub_zero] at d
  have sm (i:Group a p):0≤chip t k i ∧ chip t k i<4 :=
    ⟨Int.emod_nonneg _ (by decide:(2:ℤ)^2≠0),Int.emod_lt_of_pos _ (by decide:0<(2:ℤ)^2)⟩
  have u := sm i
  have v := sm o
  have ok : chip t k o-chip t k i ∣ (6:ℤ):=by
    rcases (show ∃ r:ℤ, -3≤r ∧ r≤3 ∧ r≠0 ∧ chip t k o-chip t k i=r from
      ⟨_,by omega,by omega,by omega,rfl⟩) with ⟨r,l,h,q,f⟩
    rw [f];interval_cases r <;> first | decide | contradiction
  have co:IsCoprime (p:ℤ) (6:ℤ):=by simpa using cop.symm.isCoprime
  have dx:(p:ℤ)∣(col m:ℤ)-col i :=co.dvd_of_dvd_mul_right
    (d.trans (mul_dvd_mul_left _ ok))
  exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr dx)).eq_of_lt_of_lt
    i.2.2.isLt m.2.2.isLt

def Checks (t k:ℕ) (i m o:Group a p) : Prop :=
  (p:ℤ)∣area (col i) (col m) (col o) (chip t k i) (chip t k m) (chip t k o)

theorem Checks.rotate (h:Checks t k i m o):Checks t k m o i:=by
  unfold Checks
  rw [show area (col m) (col o) (col i) (chip t k m) (chip t k o) (chip t k i)=
    area (col i) (col m) (col o) (chip t k i) (chip t k m) (chip t k o) by unfold area;ring]
  exact h

theorem two_more (cop:Nat.Coprime 6 p) (big:p≤2^t) (im:i≠m)
    (B:OnGrid t i m o)
    (all:Agree (2*k) (vertical t i) (vertical t m) (vertical t o))
    (near:(2:ℤ)^(2*k+2)∣vertical t m-vertical t i)
    (d:Checks t k i m o) : Agree (2*k+2) (vertical t i) (vertical t m) (vertical t o):=by
  refine ⟨near,?_⟩
  by_cases same:chip t k i=chip t k o
  · unfold chip at same
    rw [←piece_dvd all.2 (le_refl 2),same,sub_self];simp
  exact close_col big im B near all.2 (chip_link cop (piece_same near).symm same d)

#print axioms chip_link
#print axioms two_more
end Torus.Interleave
