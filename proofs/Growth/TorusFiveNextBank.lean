import TorusFiveNextEdge
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem grandBound {k:ZMod 3} (h:Feasible 3 (a+5) (2*(a+1)+9) z) (hx:x<3^(a+2)) (ns:s≠0)
    (q:Quiet 3 (a+2) (child (child (child z i) j) k))
    (q':Quiet 3 (a+2) (Torus.Tree.cut 3 (a+2) (child (child (child z i) j) k))) :
    let y:=put i (put j (put k x))
    freePart (a+1) z y (0,s)+(freePart (a+1) z y (1,1)+freePart (a+1) z y (1,2))+
      3*(3*(3*waste 3 (a+2) (a+5) (child (child (child z i) j) k) x)) ≤ 3^(a+5) := by
  have sub:({(0,s),(1,1),(1,2)}:Finset (ℕ×T)) ⊆ Allowed 3 (a+5+1):=by
    simp only [insert_subset_iff,singleton_subset_iff,allowed_iff]
    exact ⟨⟨by omega,.inl ns⟩,⟨by omega,.inl (by decide)⟩,by omega,.inl (by decide)⟩
  have hz:Lip 3 (child (child z i) j):=Lip.sub (Lip.sub h.lip i) j
  let c:=child (child (child z i) j) k
  have le (w:ℕ×T) (v:w∈Allowed 3 (a+5+1)) :
      3*(3*(3*gap (a+2) w.1 w.2 c x))≤freePart (a+1) z (put i (put j (put k x))) w :=
    ((Nat.mul_le_mul_left 3 ((Nat.mul_le_mul_left 3 (gap_branch hz k (a+2) w.1 x w.2)).trans
      (gap_branch (Lip.sub h.lip i) j (a+3) w.1 (put k x) w.2))).trans
      (gap_branch h.lip i (a+4) w.1 (put j (put k x)) w.2)).trans (gapBound h _ v)
  have f:=join_bound sub le (by
    intro w hw
    rcases mem_insert.mp hw with rfl|e
    · simp [c,gap_zero q ns]
    have V:=gap_one_zero (Lip.sub hz k) q q' (r:=1) (by decide) hx
    have W:=gap_one_zero (Lip.sub hz k) q q' (r:=2) (by decide) hx
    rcases mem_insert.mp e with rfl|e
    · simp [V,c]
    rw [mem_singleton.mp e]
    simp [W,c])
  rw [sum_insert (by simp),sum_insert (by decide),sum_singleton,←mul_sum,←mul_sum,←mul_sum] at f
  exact f.trans (totalBound h (put_lt i (put_lt j (put_lt k hx))))

#print axioms grandBound

end Torus.Pencil.Trio
