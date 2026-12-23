import TorusFiveArborPeaksMarked
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Peaks
open scoped Classical
variable {w v:ℕ→ℤ} {m l₀:ℕ} {g:ℕ→ℕ}

def Maximal (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∀r:ZMod p,r≠0 → ∃x<p^(a+1),load (a+1) d r z x=p^a

theorem maximal_iff (H:Feasible p (a+1) n z):Maximal p a d z ↔ ¬Room p a d z:=by
  constructor
  · rintro G ⟨r,N,L⟩
    obtain ⟨x,hx,U⟩:=G r N
    exact (L x hx).ne U
  unfold Room
  intro L
  push Not at L
  intro r N
  obtain ⟨x,hx,G⟩:=L r N
  exact ⟨x,hx,le_antisymm (load_any H.free hx N) G⟩

theorem successor (odd:2<p) (ha:0<a) (H:Feasible p (a+1) (2*(a+1)+2) z)
    (low:Weak p a d z) (le:d<a):Maximal p a (d+1) z:=by
  rw [maximal_iff H]
  intro L
  let S:Finset ℕ:={d,d+1}
  have T:S.card=2:=by simp [S]
  have V:Marked p a z S:=by
    intro i h
    simp only [S,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact .inl low
    exact .inr ⟨by omega,by simp [S],L⟩
  have K:=inner_price odd ha H V (by
    intro j h
    simp only [S,mem_insert,mem_singleton] at h
    omega)
  omega

theorem nextFull (odd:2<p) (H:Feasible p (a+1) (2*(a+1)+1) z)
    (low:Weak p a d z) (le:d≤a):Maximal p a (d+1) z:=by
  rw [maximal_iff H]
  intro L
  let S:Finset ℕ:={d,d+1}
  have T:S.card=2:=by simp [S]
  have V:Marked p a z S:=by
    intro i h
    simp only [S,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact .inl low
    exact .inr ⟨by omega,by simp [S],L⟩
  have K:=price odd H V (by
    intro j h
    simp only [S,mem_insert,mem_singleton] at h
    omega)
  omega

theorem twoWeak (odd:2<p) (H:Feasible p (a+1) (2*(a+1)+2) z)
    (A:Weak p a d z) (B:Weak p a e z) (de:d<e) (le:e≤a+1):
    Maximal p a (e+1) z:=by
  rw [maximal_iff H]
  intro L
  let S:Finset ℕ:={d,e,e+1}
  have T:S.card=3:=by simp [S,ne_of_lt de,show d≠e+1 by omega]
  have V:Marked p a z S:=by
    intro i h
    simp only [S,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact .inl A
    · exact .inl B
    exact .inr ⟨by omega,by simp [S],L⟩
  have K:=price odd H V (by
    intro j h
    simp only [S,mem_insert,mem_singleton] at h
    omega)
  omega

#print axioms successor
#print axioms nextFull
#print axioms twoWeak

end Peaks

end Depth

end Torus.Pencil.Arbor
