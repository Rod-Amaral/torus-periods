import TorusFiveBalanced

/-! No normalized lift has either of the two orientation distributions. -/
namespace Torus.Five.Balanced.Model
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable (M : Model)

theorem four_same (nz : M.L ≠ 0)
    (a : M.R 1 2 = 0) (b : M.R 1 3 = 0) (c : M.R 2 1 = 0) (d : M.R 2 4 = 0)
    (e : M.R 3 1 = 0) (f : M.R 3 4 = 0) (g : M.R 4 2 = 0) (h : M.R 4 3 = 0) :
    False := by
  apply nz
  rw [← M.id5,a,b,c,d,e,f,g,h]
  ring

theorem two_three
    (z01 : M.R 0 1 = 0) (z10 : M.R 1 0 = 0) (z23 : M.R 2 3 = 0)
    (z24 : M.R 2 4 = 0) (z32 : M.R 3 2 = 0) (z34 : M.R 3 4 = 0)
    (z42 : M.R 4 2 = 0) (z43 : M.R 4 3 = 0)
    (a : Sign (M.R 0 2)) (b : Sign (M.R 0 3)) (c : Sign (M.R 0 4))
    (p : Sign (M.R 1 4)) (q : Sign (M.R 1 3)) (r : Sign (M.R 1 2))
    (u20 : ∃ t, Sign t ∧ M.R 2 0 = 2*t) (u21 : ∃ t, Sign t ∧ M.R 2 1 = 2*t)
    (u30 : ∃ t, Sign t ∧ M.R 3 0 = 2*t) (u31 : ∃ t, Sign t ∧ M.R 3 1 = 2*t)
    (u40 : ∃ t, Sign t ∧ M.R 4 0 = 2*t) (u41 : ∃ t, Sign t ∧ M.R 4 1 = 2*t) :
    False := by
  obtain ⟨d,hd,d20⟩ := u20
  obtain ⟨e,he,d21⟩ := u21
  obtain ⟨f,hf,d30⟩ := u30
  obtain ⟨x,hx,d31⟩ := u31
  obtain ⟨y,hy,d40⟩ := u40
  obtain ⟨z,hz,d41⟩ := u41
  have t0 := M.id0
  have t1 := M.id1
  have t2 := M.id2
  have t3 := M.id3
  have t4 := M.id4
  simp only [z01,z10,z23,z24,z32,z34,z42,z43,d20,d21,d30,d31,d40,d41] at t0 t1 t2 t3 t4
  obtain ⟨rb,rf⟩ := pair b q hf hx (by linear_combination -t0)
  obtain ⟨_,_⟩ := pair c r he hy (by linear_combination -t1)
  obtain ⟨ra,_⟩ := pair a p hd hz (by linear_combination -t2)
  rw [ra,rb,rf] at t3 t4
  have five : (5:K) = 0 := by decide
  apply cancel a b c hd he hf
  · linear_combination -t4 + (M.R 0 2 + d - e - f) * five
  linear_combination -t3 - f*five

#print axioms four_same
#print axioms two_three
end Torus.Five.Balanced.Model
