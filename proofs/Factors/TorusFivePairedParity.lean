import TorusFivePairedGap

namespace Torus.Paired
open Finset
open scoped Classical
variable {p a : ℕ} [Fact p.Prime] {ι : Type} {S : Finset ι} {X Y : ι → ZMod p}

def cell (S : Finset ι) (X Y : ι → ZMod p) (x y : ZMod p) :=
  S.filter fun i => X i=x ∧ Y i=y

theorem once (r : regular S X Y) (m : mixed S Y) (x : ZMod p) {i} (hi : i∈S) :
    (cell S X Y x (Y i)).card=1 := by
  let T := S.filter fun j => Y j=Y i
  have inj : Set.InjOn X T := by
    intro j hj l hl e
    obtain ⟨sj,yj⟩ := mem_filter.mp hj
    obtain ⟨sl,yl⟩ := mem_filter.mp hl
    exact inject r m sj sl e (yj.trans yl.symm)
  have ex : T.image X=univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn inj,ZMod.card]
    exact (size r m).2 i hi
  obtain ⟨j,hj,hx⟩ := mem_image.mp (show x ∈ T.image X from ex.symm ▸ mem_univ _)
  have has : j∈cell S X Y x (Y i) :=
    mem_filter.mpr ⟨(mem_filter.mp hj).1,hx,(mem_filter.mp hj).2⟩
  apply card_eq_one.mpr
  refine ⟨j,eq_singleton_iff_unique_mem.mpr ⟨has,?_⟩⟩
  intro l hl
  obtain ⟨sl,xl,yl⟩ := mem_filter.mp hl
  exact inj (show l∈T from mem_filter.mpr ⟨sl,yl⟩) hj (xl.trans hx.symm)

theorem twice (r : regular S X Y) (m : ¬mixed S Y) (x : ZMod p) {i} (hi : i∈S)
    (hx : X i=x) : (cell S X Y x (Y i)).card=2 := by
  have y {j} (hj : j∈S) : Y j=Y i := by_contra fun e => m ⟨j,hj,i,hi,e⟩
  obtain ⟨j,⟨sj,ij,hj⟩,uniq⟩ := r i hi 0
  rw [zero_mul,sub_eq_zero,hx] at hj
  apply card_eq_two.mpr
  refine ⟨i,j,ij,?_⟩
  ext l
  simp only [cell,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨sl,xl,_⟩
    by_cases q : l=i
    · exact Or.inl q
    exact Or.inr (uniq l ⟨sl,Ne.symm q,by rw [xl,hx,sub_self,zero_mul]⟩)
  rintro (rfl|rfl)
  · exact ⟨hi,hx,rfl⟩
  exact ⟨sj,hj,y sj⟩

theorem parity (r : regular S X Y) (x y z : ZMod p) :
    (cell S X Y x z).card%2=(cell S X Y y z).card%2 := by
  by_cases m : mixed S Y
  · by_cases occurs : ∃ i∈S, Y i=z
    · obtain ⟨i,hi,rfl⟩ := occurs
      rw [once r m x hi,once r m y hi]
    have none (u) : cell S X Y u z=∅ := by
      apply eq_empty_of_forall_notMem
      intro i h
      exact occurs ⟨i,(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
    rw [none,none]
  have even (u) : (cell S X Y u z).card%2=0 := by
    by_cases h : (cell S X Y u z).Nonempty
    · obtain ⟨i,hi⟩ := h
      obtain ⟨si,xi,yi⟩ := mem_filter.mp hi
      rw [←yi,twice r m _ si xi]
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  rw [even,even]

theorem Board.parity (B : Board a p) (odd : 2<p) (P : Point) {D : Point} (d : short a D)
    (x y z : ZMod p) :
    (cell (B.on P D) B.X B.Y x z).card%2=(cell (B.on P D) B.X B.Y y z).card%2 :=
  Paired.parity (B.paired odd P d) x y z

#print axioms Board.parity
end Torus.Paired
