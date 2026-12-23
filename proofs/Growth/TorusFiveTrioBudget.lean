import TorusFiveTrioHeight
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

def freePart (a:ℕ) (z:ℕ→ℤ) (x:ℕ) (w:ℕ×T) := 3^(a+3)-load (a+4) w.1 w.2 z x

theorem levelBound (h:Feasible 3 (a+4) (2*a+9) z) (hx:x<3^(a+4)) {w:ℕ×T} (v:w∈Allowed 3 (a+4+1)) :
    load (a+4) w.1 w.2 z x≤3^(a+3) := by
  obtain ⟨d,r⟩:=w
  obtain ⟨le,t⟩:=allowed_iff.mp v
  rcases t with nr|f
  · exact load_any h.free hx nr
  exact top_limit h.free (d:=d) (by omega) hx _

theorem totalBound (h:Feasible 3 (a+4) (2*a+9) z) (hx:x<3^(a+4)) :
    ∑w∈Allowed 3 (a+4+1),freePart a z x w ≤ 3^(a+4) := by
  have g:=atom_total h.lip (a+3) (a+4) x
  have e (w:ℕ×T) (hw:w∈Allowed 3 (a+4+1)) :
      load (a+4) w.1 w.2 z x+freePart a z x w=3^(a+3) := by
    exact Nat.add_sub_of_le (levelBound h hx hw)
  have f:=sum_congr rfl e
  rw [sum_add_distrib,sum_const,allowed_size (Nat.succ_pos _),smul_eq_mul] at f
  have e':=((Nat.add_le_add_right g (∑w∈Allowed 3 (a+4+1),freePart a z x w))).trans f.le
  have g' : ((a+4+1)*(3-1)+1)*3^(a+3)=(a+4)*(3-1)*3^(a+3)+3^(a+4) := by
    rw [pow_succ' 3 (a+3)]
    norm_num
    ring
  exact Nat.le_of_add_le_add_left (e'.trans g'.le)

theorem gapBound (h:Feasible 3 (a+4) (2*a+9) z) (x:ℕ) {w:ℕ×T} (v:w∈Allowed 3 (a+4+1)) :
    gap (a+4) w.1 w.2 z x ≤ freePart a z x w := by
  apply gap_le
  intro y hy _
  have g:=levelBound h hy v
  unfold freePart
  omega

theorem groupBound (h:Feasible 3 (a+4) (2*a+9) z) (hx:x<3^(a+2)) (ns:s≠0)
    (q:Quiet 3 (a+2) (child (child z i) j))
    (q':Quiet 3 (a+2) (Torus.Tree.cut 3 (a+2) (child (child z i) j))) :
    let y:=put i (put j x)
    freePart a z y (0,s)+(freePart a z y (1,1)+freePart a z y (1,2))+
      3*(3*waste 3 (a+2) (a+4) (child (child z i) j) x) ≤ 3^(a+4) := by
  have sub:({(0,s),(1,1),(1,2)}:Finset (ℕ×T)) ⊆ Allowed 3 (a+4+1):=by
    simp only [insert_subset_iff,singleton_subset_iff,allowed_iff]
    exact ⟨⟨by omega,.inl ns⟩,⟨by omega,.inl (by decide)⟩,by omega,.inl (by decide)⟩
  let c:=child (child z i) j
  have le (w:ℕ×T) (v:w∈Allowed 3 (a+4+1)) :
      3*(3*gap (a+2) w.1 w.2 c x)≤freePart a z (put i (put j x)) w :=
    ((Nat.mul_le_mul_left 3 (gap_branch (Lip.sub h.lip i) j (a+2) w.1 x w.2)).trans
      (gap_branch h.lip i (a+3) w.1 (put j x) w.2)).trans (gapBound h _ v)
  have f:=join_bound sub le (by
    intro w hw
    rcases mem_insert.mp hw with rfl|e
    · simp [c,gap_zero q ns]
    have V:=gap_one_zero (Lip.sub (Lip.sub h.lip i) j) q q' (r:=1) (by decide) hx
    have W:=gap_one_zero (Lip.sub (Lip.sub h.lip i) j) q q' (r:=2) (by decide) hx
    rcases mem_insert.mp e with rfl|e
    · simp [V,c]
    rw [mem_singleton.mp e]
    simp [W,c])
  rw [sum_insert (by simp),sum_insert (by decide),sum_singleton,←mul_sum,←mul_sum] at f
  exact f.trans (totalBound h (put_lt i (put_lt j hx)))

#print axioms groupBound
end Torus.Pencil.Trio
