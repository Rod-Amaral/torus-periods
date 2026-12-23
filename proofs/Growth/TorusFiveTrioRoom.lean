import TorusFiveTrioNine
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def room (z:ℕ→ℤ) (x:ℕ) (w:ℕ×T) := 27-load 4 w.1 w.2 z x

theorem limits (h:Feasible 3 4 9 z) (hx:x<3^4) {w:ℕ×T} (v:w∈Allowed 3 5) :
    load 4 w.1 w.2 z x≤27 := by
  obtain ⟨d,r⟩:=w
  obtain ⟨le,t⟩:=allowed_iff.mp v
  rcases t with nr|f
  · exact load_any h.free hx nr
  exact top_limit h.free (d:=d) (by omega) hx _

theorem total_room (h:Feasible 3 4 9 z) (hx:x<3^4) :
    ∑w∈Allowed 3 5,room z x w ≤ 81 := by
  have g:=atom_total h.lip 3 4 x
  have e (w:ℕ×T) (hw:w∈Allowed 3 5) :
      load 4 w.1 w.2 z x+room z x w=27 := by
    exact Nat.add_sub_of_le (limits h hx hw)
  have f:=sum_congr rfl e
  rw [sum_add_distrib,sum_const,allowed_size (by decide),smul_eq_mul] at f
  change 216≤∑w∈Allowed 3 5,load 4 w.1 w.2 z x at g
  omega

theorem le_room (h:Feasible 3 4 9 z) (x:ℕ) {w:ℕ×T} (v:w∈Allowed 3 5) :
    gap 4 w.1 w.2 z x ≤ room z x w := by
  apply gap_le
  intro y hy _
  have g:=limits h hy v
  unfold room
  omega

theorem room_group (h:Feasible 3 4 9 z) (hx:x<3^2) (ns:s≠0)
    (q:Quiet 3 2 (child (child z i) j))
    (q':Quiet 3 2 (Torus.Tree.cut 3 2 (child (child z i) j))) :
    let y:=put i (put j x)
    room z y (0,s)+(room z y (1,1)+room z y (1,2))+
      3*(3*waste 3 2 4 (child (child z i) j) x) ≤ 81 := by
  have sub:({(0,s),(1,1),(1,2)}:Finset (ℕ×T)) ⊆ Allowed 3 5:=by
    simp only [insert_subset_iff,singleton_subset_iff,allowed_iff]
    exact ⟨⟨by decide,.inl ns⟩,by decide⟩
  let c:=child (child z i) j
  have le (w:ℕ×T) (v:w∈Allowed 3 5) :
      3*(3*gap 2 w.1 w.2 c x)≤room z (put i (put j x)) w :=
    ((Nat.mul_le_mul_left 3 (gap_branch (Lip.sub h.lip i) j 2 w.1 x w.2)).trans
      (gap_branch h.lip i 3 w.1 (put j x) w.2)).trans (le_room h _ v)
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
  exact f.trans (total_room h (put_lt i (put_lt j hx)))

#print axioms room_group

end Torus.Pencil.Trio
