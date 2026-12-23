import TorusFiveDepthAll
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def postponed (a b:ℕ) (z:ℕ→ℤ) (x:ℕ) :=
  ∑w∈Allowed 3 (b+1),if 2≤w.1 then gap a w.1 w.2 z x else 0

theorem delayed_branch (hz:Lip 3 z) (i:T) (a b x:ℕ) :
    3*postponed a b (child z i) x≤postponed (a+1) b z (put i x) := by
  rw [postponed,postponed,mul_sum]
  apply sum_le_sum
  intro w _
  split
  · exact gap_branch hz i a w.1 x w.2
  simp

theorem delayed_quiet (hz:Lip 3 z) (q:Quiet 3 a z)
    (v:Quiet 3 a (Torus.Tree.cut 3 a z)) (hx:x<3^a) (hb:2≤b) :
    postponed a b z x=waste 3 a b z x := by
  apply sum_congr rfl
  rintro ⟨d,r⟩ hw
  have E:=(allowed_iff.mp hw).2
  dsimp only at E ⊢
  split
  · rfl
  next e =>
    have nr:r≠0:=E.resolve_right (by omega)
    rcases (by omega:d=0 ∨ d=1) with rfl|rfl
    · exact (gap_zero q nr x).symm
    exact (gap_one_zero hz q v nr hx).symm

theorem initial (h:Feasible 3 (a+4) (2*(a+4)+1) z) (hx:x<3^(a+4)) :
    3^(a+3)+postponed (a+4) (a+4) z x ≤ early (a+4) z x := by
  let S:Finset (ℕ×T):={(0,1),(0,2),(1,1),(1,2)}
  have sub:S ⊆ Allowed 3 (a+4+1):=by
    simp only [S,insert_subset_iff,singleton_subset_iff,allowed_iff]
    exact ⟨⟨by omega,.inl (by decide)⟩,⟨by omega,.inl (by decide)⟩,
      ⟨by omega,.inl (by decide)⟩,by omega,.inl (by decide)⟩
  let u:=fun w:ℕ×T=>if 2≤w.1 then gap (a+4) w.1 w.2 z x else 0
  have le (w:ℕ×T) (hw:w∈Allowed 3 (a+4+1)) : u w≤freePart a z x w:=by
    unfold u
    split
    · exact gapBound (a:=a) h x hw
    exact Nat.zero_le _
  have g:=(join_bound sub le (by simp [S,u])).trans (totalBound (a:=a) h hx)
  change (∑w∈S,freePart a z x w)+postponed (a+4) (a+4) z x≤3^(a+4) at g
  unfold S at g
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,
    pow_succ' 3 (a+3)] at g
  dsimp only [freePart] at g
  unfold early
  omega

#print axioms initial

end Torus.Pencil.Trio.Deeper
