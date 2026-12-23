import TorusFiveDigitTilt
namespace Torus.TwoRows
open Finset
open scoped Classical
variable {p b d h : ℕ} [Fact p.Prime] {I : Type} {f : I → Point} {A B C : Point}
local notation "F" => ZMod p

theorem first_break {P:ℕ → Prop} (start:P 0) (last:¬P b) :
    ∃ k:ℕ,k<b ∧ P k ∧ ¬P (k+1) := by
  induction b with
  | zero => contradiction
  | succ b ih =>
    by_cases h:P b
    · exact ⟨b,by omega,h,last⟩
    obtain ⟨k,lt,u,v⟩ := ih h
    exact ⟨k,by omega,u,v⟩

theorem cut_line (lt:d<b) (u:B.2≡A.2 [ZMOD (p^d:ℕ)]) (v:C.2≡A.2 [ZMOD (p^d:ℕ)]) :
    Line p (p^b) A B C ↔ Line p (p^(b-d)) (cut (p^d) A) (cut (p^d) B) (cut (p^d) C) := by
  have eq := strip (p:=p) (b:=p^(b-d)) (Nat.pow_pos (Tree.prime p).pos) u v
  rwa [←pow_add,Nat.add_sub_of_le lt.le] at eq

theorem line_test : ¬Line p (p^b) A B C ↔ separates p b A B C := by
  constructor
  · intro no
    let P (k:ℕ) := B.2≡A.2 [ZMOD (p^k:ℕ)] ∧ C.2≡A.2 [ZMOD (p^k:ℕ)]
    have endp : ¬P b := fun h => no (flat_row h.1 h.2)
    obtain ⟨k,lt,⟨u,v⟩,mix⟩ := first_break (P:=P) (by simp [P,Int.modEq_one]) endp
    refine ⟨k,lt,u,v,fun eq => no ((cut_line lt u v).mpr (det_test ?_ eq))⟩
    change digit p (p^k) B≠digit p (p^k) A ∨ digit p (p^k) C≠digit p (p^k) A
    have pos := Nat.pow_pos (Tree.prime p).pos (n:=k)
    rw [Ne,Ne,cast_y pos u,cast_y pos v,←pow_succ]
    exact not_and_or.mp mix
  rintro ⟨k,lt,u,v,bad⟩ h
  apply bad
  apply (plane_det (Tree.prime p) _ _ _).mp
  obtain ⟨i,j,x,y,a,c,z,w⟩ := (cut_line lt u v).mp h
  have dv := Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega : b-k≠0))
  exact ⟨i,j,x,y,a,c.of_dvd dv,z,w.of_dvd dv⟩

theorem factor_test {m n:ℕ} (co:Nat.Coprime (m*n) (p*p^b)) :
    Cap (m*p) (n*p^b) f ↔ ∀ i j k, i≠j → i≠k → j≠k →
      Line m n (f i) (f j) (f k) → separates p b (f i) (f j) (f k) := by
  simp only [Cap,split co,←line_test,not_and]

#print axioms line_test
#print axioms factor_test
end Torus.TwoRows
