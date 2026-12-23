import TorusFiveArborNineTimes
import TorusFiveBlockOptions

namespace Torus.Pencil.Fuse.Arbor
open Torus.Tree Wing
variable {m M a p:ℕ}

/-- The new factor of nine persists in all widths with 81 as a divisor. -/
theorem nineFactor (hm:1<m) (h:81∣m) (H:SetPeriod m M):
    3^(2*m.factorization 3+2)∣M:=by
  have E:4≤m.factorization 3:=
    ((prime 3).pow_dvd_iff_le_factorization (by omega:m≠0)).mp h
  have D:3∈m.primeFactors:=Nat.mem_primeFactors.mpr ⟨prime 3,by omega,by omega⟩
  have F:=(power_full_iff (prime 3) (by omega:0<m.factorization 3)).mp
    (full_component hm ((setPeriod_iff hm).mp H) D)
  exact ((prime 3).pow_dvd_iff_le_factorization ((setPeriod_iff hm).mp H).1.ne').mpr
    ((ternaryLower E).trans F)

theorem nineSquare (hm:1<m) (h:81∣m) (H:SetPeriod m M):9*m^2∣2*M:=by
  have D:=period_square hm H
  have pos:0<2*M:=Nat.mul_pos (by decide) ((setPeriod_iff hm).mp H).1
  have W:=((prime 3).pow_dvd_iff_le_factorization pos.ne').mp
    (dvd_mul_of_dvd_right (nineFactor hm h H) 2)
  have V:=Nat.div_pos (Nat.le_of_dvd pos D) (Nat.pow_pos (by omega:0<m))
  have J:3^2∣2*M/m^2:=by
    apply ((prime 3).pow_dvd_iff_le_factorization V.ne').mpr
    rw [Nat.factorization_div D,Finsupp.tsub_apply,Nat.factorization_pow,
        smul_apply,smul_eq_mul]
    omega
  rw [←Nat.div_mul_cancel D]
  exact Nat.mul_dvd_mul J dvd_rfl

theorem ternaryPair (a4:a=4 ∨ a=5) (hp:p.Prime) (big:41≤p):
    (exactFormula (3^a*p)).factorization 3=2*a+2+(Nat.clog 3 (p+1)-1):=by
  have sq:heightIndex 3 2=5:=by
    rw [heightIndex,formula_odd_square 3 (prime 3) (by decide), (prime 3).factorization_pow]
    simp
  rcases a4 with rfl|rfl
  · have E:=Block.double_jump (prime 3) (by decide) (by decide) (by decide:0<2) hp
      (by omega) (by omega) (by rw [tenth,sq])
    rw [tenth] at E
    exact E
  have E:=Block.double_jump (prime 3) (by decide) (by decide) (by decide:0<3) hp
      (by omega) (by omega) (by rw [twelfth,Trio.three_cost])
  rw [twelfth] at E
  exact E

theorem pairOptions (a4:a=4 ∨ a=5) (hp:p.Prime) (big:41≤p):
    let u:=3^(2*a+2+(Nat.clog 3 (p+1)-1))
    exactFormula (3^a*p)=u*p^2 ∨ exactFormula (3^a*p)=u*p^3:=by
  have G:=Nat.pow_le_pow_left big 2
  have W:2*3^a≤p^2:=by
    rcases a4 with rfl|rfl <;> norm_num at G ⊢ <;> omega
  exact Block.options (prime 3) (by omega) hp (by omega) W (ternaryPair a4 hp big)

theorem pairFormula (a4:a=4 ∨ a=5) (hp:p.Prime) (g:2*3^a<p):
    exactFormula (3^a*p)=3^(2*a+2+(Nat.clog 3 (p+1)-1))*p^2:=by
  have E:heightIndex 3 a=2*a+2:=by
    rcases a4 with rfl|rfl
    · exact tenth
    exact twelfth
  have P:12*3+4≤p:=by
    rcases a4 with rfl|rfl <;> norm_num at g ⊢ <;> omega
  have F:0<a:=by omega
  rw [Linear.formula (prime 3) F hp (.inr P) g,power_index (prime 3) F,E,pow_add _ (2*a+2)]

theorem pairPeriod (a4:a=4 ∨ a=5) (hp:p.Prime) (g:2*3^a<p):
    SetPeriod (3^a*p) M ↔ 0<M ∧ 3^(2*a+2+(Nat.clog 3 (p+1)-1))*p^2∣M:=by
  have U:1<3^a*p:=(Nat.one_lt_pow (by omega:a≠0) (by decide:1<(3:ℕ))).trans_le
    (Nat.le_mul_of_pos_right _ hp.pos)
  rw [period_iff_formula_dvd U,pairFormula a4 hp g]

#print axioms nineFactor
#print axioms nineSquare
#print axioms ternaryPair
#print axioms pairOptions
#print axioms pairFormula
#print axioms pairPeriod
end Torus.Pencil.Fuse.Arbor
