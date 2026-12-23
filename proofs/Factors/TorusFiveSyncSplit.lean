import TorusFiveSyncRise
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}

theorem Feasible.asynchronous (h:Feasible 2 (b+4+t) (2*(b+4+t)-1) z)
    (base:Prefix 2 (b+4+t) (t+1) z) :
    ¬EveryFiber 2 (b+4+t) (t+1) z := by
  rw [show b+4+t=b+2+t+1+1 by omega] at *
  obtain ⟨f,v⟩ := base.tint
  intro g
  exact (g.split (a:=b+1) v h.lip).binary v h

theorem Tint.binary_middle (v:Tint 2 (a+4) 1 z f)
    (h:Feasible 2 (a+4) (2*(a+4)-1) z) (m:Moves 2 (a+4) f) :
    (∃ i:ZMod 2,Moves 2 (a+3) (f ∘ put i)) ∧ (∃ l:ZMod 2,¬Moves 2 (a+3) (f ∘ put l)) := by
  constructor
  · by_contra! no
    have first : First 2 (a+3) f := frozen_iff.mpr no
    obtain ⟨i,l,ne⟩ := first.shift m
    have g := v.price (a:=a+2) (k:=0) (by omega) h ne (by rintro rfl;exact ne rfl)
      (first i) (first l) (by simp)
    rw [heightIndex,formula_binary (a+2+1) (by omega),Nat.factorization_pow_self Nat.prime_two] at g
    omega
  by_contra! no
  have E : EvenSplit 2 (a+1) (0+1+1) f := by
    rw [EvenSplit]
    refine ⟨m,fun i => ?_⟩
    rw [EvenSplit]
    refine ⟨no i,fun l => ?_⟩
    rw [EvenSplit]
    have w := (v.down h.lip i).first (fun _ _ _ _ d => (Lip.sub h.lip i) d)
    exact ⟨_,w l⟩
  exact E.binary v h

#print axioms Feasible.asynchronous
#print axioms Tint.binary_middle
end Torus.Pencil
