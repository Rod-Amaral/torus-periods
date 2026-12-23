import TorusFivePairedApart

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u : ℤ} {D P : Point} {t : ZMod p}

noncomputable def Board.cross (B : Board a p) (z t : ZMod p) :=
  cell univ B.X B.Y t z

theorem Board.in_cross (B : Board a p) {i : Idx a p} :
    i∈B.cross z t ↔ B.X i=t ∧ B.Y i=z := by simp [Board.cross,cell]

theorem Board.cross_le (B : Board a p) (odd : 2<p) (z r s : ZMod p) :
    (B.cross z r).card≤(B.cross z s).card := by
  choose F f _ using fun i => B.column odd i
  apply card_le_card_of_injOn (fun i => F i s)
  · intro i hi
    have yi := (B.in_cross.mp hi).2
    exact B.in_cross.mpr ⟨(f i).x s,((f i).y s).trans yi⟩
  intro i hi j hj eq
  have x := (f i).loc s
  change F i s=F j s at eq
  rw [eq] at x
  obtain ⟨xi,yi⟩ := B.in_cross.mp hi
  obtain ⟨xj,yj⟩ := B.in_cross.mp hj
  by_contra n
  apply B.separate odd n (xi.trans xj.symm) (yi.trans yj.symm) 0
  rw [B.col_eq,zero_mul,zero_mul,sub_zero,sub_zero]
  exact x.symm.trans ((f j).loc s)

theorem Flat.full (base : Flat B z t (a+k)) (h : Range a p) (beam : Beam a k u)
    (d : short a D) (e : Represents a k u D) {i} (hi : i∈B.cross z t) :
    B.dense z (B.f i) D := by
  have on := (e.on B (B.f i) i).mpr (by rfl)
  obtain ⟨xi,yi⟩ := B.in_cross.mp hi
  refine ⟨?_,i,on,yi⟩
  obtain ⟨j,⟨sj,ij,hj⟩,_⟩ := B.paired h.odd (B.f i) d _ on 0
  rw [zero_mul,sub_eq_zero,xi] at hj
  refine ⟨j,sj,i,on,?_⟩
  intro yj
  exact ij (base.separate h beam xi yi hj (yj.trans yi) ((e.on _ _ _).mp sj))

theorem Flat.transport (base : Flat B z t (a+k)) (h : Range a p) (beam : Beam a k u)
    (r : ZMod p) {j} (hj : j∈B.cross z r) :
    ∃ i∈B.cross z t, Agree (a+1+k) (stripe k u (B.f i)) (stripe k u (B.f j)) := by
  obtain ⟨D,d,e⟩ := beam.exists
  let S := B.cross z t
  have pick (i : Idx a p) : ∃ l, i∈S → l∈B.cross z r ∧ l∈B.on (B.f i) D := by
    by_cases q : i∈S
    · obtain ⟨G,g,on,_⟩ := B.dense_track h.odd d (base.full h beam d e q)
      exact ⟨_,fun _ => ⟨B.in_cross.mpr ⟨g.x r,g.y r⟩,on r⟩⟩
    exact ⟨j,fun v => (q v).elim⟩
  choose g ok using pick
  have inj : Set.InjOn g S := by
    intro i hi l hl eq
    have x := (e.on _ _ _).mp (ok i hi).2
    rw [eq] at x
    obtain ⟨xi,yi⟩ := B.in_cross.mp hi
    obtain ⟨xl,yl⟩ := B.in_cross.mp hl
    exact base.separate h beam xi yi xl yl (x.trans ((e.on _ _ _).mp (ok l hl).2).symm)
  have im : S.image g=B.cross z r := by
    apply eq_of_subset_of_card_le
    · intro l hl
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
      exact (ok i hi).1
    rw [card_image_of_injOn inj]
    exact B.cross_le h.odd z r t
  rw [←im] at hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact ⟨i,hi,(e.on _ _ _).mp (ok i hi).2⟩

#print axioms Flat.transport
end Torus.Paired
