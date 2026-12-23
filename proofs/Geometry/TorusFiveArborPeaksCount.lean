import TorusFiveArborPeaksLimit
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Peaks
open scoped Classical
variable {w v:ℕ→ℤ} {m l₀:ℕ} {g:ℕ→ℕ}

def Strong (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∀r:ZMod p,r≠0 → ∃x<p^(a+1),p^a≤2*load (a+1) d r z x

theorem weak_iff:Weak p a d z ↔ ¬Strong p a d z:=by
  unfold Weak Strong Thin
  push Not
  rfl

noncomputable def good (p a n:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Finset ℕ:=
  (range (n-(a+1))).filter fun j=>Strong p a j z

theorem peak_count (odd:2<p) (H:Feasible p (a+1) n z):
    a+1≤(good p a n z).card:=by
  let R:=range (n-(a+1))
  let S:=R.filter (fun j=>¬Strong p a j z)
  have L:=limit (S:=S) odd H (fun j h=>weak_iff.mpr (mem_filter.mp h).2)
    (fun j h=>by have:=mem_range.mp (mem_filter.mp h).1;omega)
  have E:(good p a n z).card+S.card=R.card:=card_filter_add_card_filter_not ..
  unfold R at E
  rw [card_range] at E
  omega

theorem doubles (odd:2<p) (ha:0<a) (H:Feasible p (a+1) (2*(a+1)+2) z)
    (ne:d≠e) (de:d≤a) (ee:e≤a):
    Strong p a d z ∨ Strong p a e z:=by
  by_contra! L
  let S:Finset ℕ:={d,e}
  have T:S.card=2:=by simp [S,ne]
  have V:∀j∈S,Weak p a j z:=by
    simp [S,weak_iff,L]
  have X:=inner_limit odd ha H V (by
    intro j h
    simp only [S,mem_insert,mem_singleton] at h
    omega)
  omega

theorem minimum (odd:2<p) (H:Feasible p (a+1) (2*(a+1)+1) z)
    (ne:d≠e) (de:d≤a+1) (ee:e≤a+1):
    Strong p a d z ∨ Strong p a e z:=by
  by_contra! L
  let S:Finset ℕ:={d,e}
  have T:S.card=2:=by simp [S,ne]
  have V:∀j∈S,Weak p a j z:=by
    simp [S,weak_iff,L]
  have X:=limit odd H V (by
    intro j h
    simp only [S,mem_insert,mem_singleton] at h
    omega)
  omega

#print axioms peak_count
#print axioms doubles
#print axioms minimum

end Peaks

end Depth

end Torus.Pencil.Arbor
