import TorusFivePeakWall
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d k t:ℕ} {i j l A B:ZMod p} {f:ℕ→ZMod p}

def Beyond (p a:ℕ) (f:ℕ→ZMod p) (i A:ZMod p) :=
  ∃ l:ZMod p, l≠i ∧ ∃ x<p^a, f (put l x)≠A

theorem Beyond.unique (g:¬Beyond p a f i A) (h:¬Beyond p a f i B) : A=B := by
  unfold Beyond at g h
  push Not at g h
  have pos := Nat.pow_pos (prime p).pos (n:=a)
  have ne : i+1≠i := by simp
  exact (g _ ne 0 pos).symm.trans (h _ ne 0 pos)

theorem Tint.reach (ho:2<p) (v:Tint p (a+4) d z f) (h:Feasible p (a+4) n z)
    (bound:n<heightIndex p (a+3)+d+2)
    (ne:A≠B) (aa:Trail p a A 0 (f ∘ put i ∘ put j)) (bb:Trail p a B 0 (f ∘ put i ∘ put j)) :
    ∃ C:F, Trail p a C 2 f := by
  have path {C:F} (s:Trail p a C 0 (f ∘ put i ∘ put j))
      (out:Beyond p (a+3) f i C) (mid:Beyond p (a+2) (f ∘ put i) j C) :
      ∃ D:F, Trail p a D 2 f := by
    obtain ⟨l,li,y,hy,vy⟩ := out
    obtain ⟨u,uj,x,hx,vx⟩ := mid
    exact ⟨C,.up li hy vy (.up uj hx vx s)⟩
  have conflict {C D:F} (cd:C≠D) (top:¬Beyond p (a+3) f i C)
      (mid:¬Beyond p (a+2) (f ∘ put i) j D) : False := by
    unfold Beyond at top mid
    push Not at top mid
    have li : i+1≠i := by simp
    exact bound.not_ge (v.wall (a:=a+2) ho (by omega) h li cd (top _ li) mid)
  by_cases u:Beyond p (a+3) f i A
  · by_cases s:Beyond p (a+2) (f ∘ put i) j A
    · exact path aa u s
    exact path bb (Classical.byContradiction fun t => conflict ne.symm t s)
      (Classical.byContradiction fun t => ne (Beyond.unique s t))
  exact path bb (Classical.byContradiction fun t => ne (Beyond.unique u t))
    (Classical.byContradiction fun t => conflict ne u t)

#print axioms Tint.reach
end Torus.Pencil
