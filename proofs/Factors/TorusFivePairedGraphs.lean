import TorusFivePairedVertical

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p : ℕ} [Fact p.Prime] (B : Board a p)

theorem Board.vertical_mix (odd : 2<p) (t : ℤ) (i : Idx a p) :
    mixed (B.on (B.f i) (t,1)) B.Y := by
  by_contra no
  have b := B.thin odd no
  rw [B.vertical_size odd] at b
  omega

theorem Board.track (odd : 2<p) (t : ℤ) (i : Idx a p) :
    ∃ F, Track B (B.Y i) F ∧ (∀ r,F r∈B.on (B.f i) (t,1)) ∧
        ∀ j∈B.on (B.f i) (t,1), B.Y j=B.Y i → F (B.X j)=j := by
  have hi := (B.vertical t i i).mpr rfl
  have reg := B.vertical_pair odd t i
  have m := B.vertical_mix odd t i
  choose F h using fun x => card_eq_one.mp (once reg m x hi)
  have f (x) : F x∈B.on (B.f i) (t,1) ∧ B.X (F x)=x ∧ B.Y (F x)=B.Y i := by
    exact mem_filter.mp ((h x).symm ▸ mem_singleton_self (F x) :
      F x∈cell (B.on (B.f i) (t,1)) B.X B.Y x (B.Y i))
  refine ⟨F,⟨fun x => (f x).2.1,fun x => (f x).2.2,_,_,fun x => (f x).1⟩,
    fun x => (f x).1,?_⟩
  intro j hj yj
  exact inject reg m (f _).1 hj (f _).2.1 ((f _).2.2.trans yj.symm)

theorem Board.separate (odd : 2<p) {i j : Idx a p} (ne : i≠j) (x : B.X i=B.X j)
    (y : B.Y i=B.Y j) (t : ℤ) : B.col t i≠B.col t j := by
  intro h
  exact ne (inject (B.vertical_pair odd t j) (B.vertical_mix odd t j)
    ((B.vertical t _ _).mpr h) ((B.vertical t _ _).mpr rfl) x y)

#print axioms Board.track
#print axioms Board.separate
end Torus.Paired
