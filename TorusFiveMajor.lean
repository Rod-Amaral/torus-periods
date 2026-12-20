import TorusFiveConcentration
import TorusFiveBeams

/-! Any largest cell contains all but at most four points of an oval. -/
namespace Torus.Concentration
open Finset Tall Average
variable {q p : ℕ} [Fact q.Prime] {ι : Type}

theorem major (size : 12*q+4 < p+1)
    (S : ZMod q → Finset (XY p))
    (V : Finset ι) (G : ι → XY p) (R d : ι → ZMod q)
    (hv : ∀ i ∈ V, G i ∈ S (R i) ∧ ∃ s, G i ∉ S s)
    (diff : ∀ u r, S u ≠ S r → p+1 ≤ ((part V R u).filter fun i => G i ∉ S r).card + 4)
    (rows : ∀ r, p+1 ≤ (part V R r).card + 4)
    (cap : ∀ c e, (part V (turn R d c) e).card ≤ p+1)
    (inside : ∀ r c j, j ∈ V → G j ∉ S r →
      (part (part V R r) (turn R d c) (turn R d c j)).card ≤
        budget (p+1) (part V (turn R d c) (turn R d c j)).card)
    (r z : ZMod q) (peak : ∀ u v, (cell V R d u v).card ≤ (cell V R d r z).card) :
    p + 1 ≤ (cell V R d r z).card + 4 := by
  classical
  have two := (Tree.prime q).two_le
  have some : 0 < (part V R r).card := by have := rows r;omega
  obtain ⟨i,hi⟩ := card_pos.mp some
  obtain ⟨vi,ri⟩ := mem_part.mp hi
  obtain ⟨tag,u,miss⟩ := hv i vi
  rw [ri] at tag
  have su : S u ≠ S r := fun eq => miss (eq.symm ▸ tag)
  have ur : u ≠ r := fun e => su (congrArg S e)
  let F := (part V R u).filter fun i => G i ∉ S r
  let B (c : ZMod q) := F ∩ beam V R d r z c
  let D (c : ZMod q) := p+1-(beam V R d r z c).card
  have coverage : F ⊆ ((slopes q).biUnion B) ∪ cell V R d u z := by
    intro x hx
    obtain ⟨vx,rx⟩ := mem_part.mp (mem_filter.mp hx).1
    by_cases h : d x = z
    · exact mem_union_right _ (mem_cell.mpr ⟨vx,rx,h⟩)
    obtain ⟨c,hc,xc⟩ := crossing vx (show R x ≠ r by rwa [rx]) h
    exact mem_union_left _ (mem_biUnion.mpr ⟨c,hc,mem_inter.mpr ⟨hx,xc⟩⟩)
  have cover : p+1 ≤ (∑ c ∈ slopes q, (B c).card)+(cell V R d r z).card+4 := by
    exact (diff u r su).trans (Nat.add_le_add_right ((card_le_card coverage).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le (peak u z)))) 4)
  have avail (c) : (beam V R d r z c).card ≤ p+1 := cap _ _
  refine direction_bound (slopes q) D (fun c => (B c).card) (by rw [count_slopes];omega)
    (by rw [count_slopes];omega) cover ?_ (allowance rows peak avail) ?_ ?_
  · intro c hc
    let y := (u-(r-c*z))/c
    have nz := (mem_erase.mp hc).1
    have sub : B c ⊆ cell V R d u y := by
      intro x hx
      obtain ⟨fx,bx⟩ := mem_inter.mp hx
      obtain ⟨vx,rx⟩ := mem_part.mp (mem_filter.mp fx).1
      refine mem_cell.mpr ⟨vx,rx,(eq_div_iff nz).mpr ?_⟩
      have ex := (mem_part.mp bx).2
      rw [turn,rx] at ex
      linear_combination -ex
    exact (card_le_card sub).trans (peak u y)
  · intro c _ pos
    obtain ⟨j,hj⟩ := card_pos.mp pos
    obtain ⟨fj,bj⟩ := mem_inter.mp hj
    obtain ⟨vj,tj⟩ := mem_part.mp bj
    have info := inside r c j vj (mem_filter.mp fj).2
    rw [tj] at info
    have sub : cell V R d r z ⊆ part (part V R r) (turn R d c) (r-c*z) := by
      intro i hi
      exact mem_part.mpr ⟨(mem_part.mp hi).1,(mem_part.mp (in_beam c hi)).2⟩
    exact (card_le_card sub).trans info
  intro c _ _
  have dis : Disjoint (cell V R d r z) (B c) := by
    apply disjoint_left.mpr
    intro j hj hj'
    have rj := (mem_cell.mp hj).2.1
    have uj := (mem_part.mp (mem_filter.mp (mem_inter.mp hj').1).1).2
    exact ur (uj.symm.trans rj)
  have hi := card_le_card (union_subset (in_beam (V:=V) (R:=R) (d:=d) (r:=r) (z:=z) c)
    (show B c ⊆ beam V R d r z c from inter_subset_right))
  rw [card_union_of_disjoint dis] at hi
  have := avail c
  unfold D
  omega

#print axioms major
end Torus.Concentration
