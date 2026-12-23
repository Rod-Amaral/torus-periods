import TorusFiveSlackUnequal
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y h:ℕ} {r i l:ZMod p} {S:Finset (ℕ × ZMod p)}


variable {j t s:ZMod p}

theorem gap_one_zero (hz:Lip p z) (q:Quiet p a z) (v:Quiet p a (Torus.Tree.cut p a z))
    (hr:r≠0) (_hx:x<p^a) : gap a 1 r z x=0 := by
  apply Nat.eq_zero_of_le_zero
  apply gap_le
  intro y hy _
  rw [shift_load hz q 0 r hy,v y hy r (mem_units.mpr hr)];exact Nat.zero_le _

theorem corner_sum (hz:Lip p z) (hb:1≤b) (hx:x<p^a) (nr:r≠0) (ns:s≠0)
    (q:Quiet p a (child (child z i) j))
    (q':Quiet p a (Torus.Tree.cut p a (child (child z i) j))) :
    gap (a+2) 0 s z (put i (put j x))+gap (a+2) 1 r z (put i (put j x))+
      p*(p*waste p a b (child (child z i) j) x) ≤ waste p (a+2) b z (put i (put j x)) := by
  have sub:({(0,s),(1,r)}:Finset (ℕ×F)) ⊆ Allowed p (b+1):=by
    simp only [insert_subset_iff,singleton_subset_iff,allowed_iff]
    exact ⟨⟨by omega,.inl ns⟩,⟨by omega,.inl nr⟩⟩
  let c:=child (child z i) j
  have le (w:ℕ×F) (_:w∈Allowed p (b+1)) :
      p*(p*gap a w.1 w.2 c x)≤gap (a+2) w.1 w.2 z (put i (put j x)) :=
    (Nat.mul_le_mul_left p (gap_branch (Lip.sub hz i) j a w.1 x w.2)).trans
      (gap_branch hz i _ _ _ _)
  have f:=join_bound sub le (by
    intro w hw
    rcases mem_insert.mp hw with rfl|e
    · simp [c,gap_zero q ns]
    rw [mem_singleton.mp e]
    have V:=gap_one_zero (Lip.sub (Lip.sub hz i) j) q q' nr hx
    simp [V,c])
  rw [sum_insert (by simp),sum_singleton,←mul_sum,←mul_sum] at f
  exact f

#print axioms corner_sum

end Torus.Pencil
