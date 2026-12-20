import TorusFiveBinaryGroups

/-! A common subarc of two ovals rules out equality on the square for p ≥ 11. -/
namespace Torus.BinaryCases
open Finset
variable {p : ℕ} {f : Fin (2*(p+1)) → Point}

theorem groups_eq (hp : p.Prime) (ho : 2 < p)
    (cap : Cap (2*p) (2*p) f) (A : XY 2) :
    2*(cell f A).card = p+1 := by
  have bound {A B : XY 2} (ne : A ≠ B) := pair_bound hp ho cap ne
  have h := four_cells (f:=f)
  rw [Fintype.card_fin] at h
  have a := bound (A:=(0,0)) (B:=(0,1)) (by decide)
  have b := bound (A:=(0,0)) (B:=(1,0)) (by decide)
  have c := bound (A:=(0,0)) (B:=(1,1)) (by decide)
  have d := bound (A:=(0,1)) (B:=(1,0)) (by decide)
  have e := bound (A:=(0,1)) (B:=(1,1)) (by decide)
  have g := bound (A:=(1,0)) (B:=(1,1)) (by decide)
  have cases : ∀ a : XY 2, a=(0,0) ∨ a=(0,1) ∨ a=(1,0) ∨ a=(1,1) := by decide
  rcases cases A with rfl|rfl|rfl|rfl <;> omega

def cloud (f : Fin (2*(p+1)) → Point) (A : XY 2) := (cell f A).image (fun i => xy p (f i))

theorem pair_cloud (hp : p.Prime) (ho : 2 < p)
    (cap : Cap (2*p) (2*p) f) {A B : XY 2} (ne : A ≠ B) :
    Arc (cloud f A ∪ cloud f B) ∧ (cloud f A ∪ cloud f B).card = p+1 ∧
    2*(cloud f A).card = p+1 ∧ Disjoint (cloud f A) (cloud f B) := by
  have na := groups_eq hp ho cap A
  have nb := groups_eq hp ho cap B
  have count : (cell f A ∪ cell f B).card = p+1 := by
    rw [card_union_of_disjoint (single ne)]; omega
  have res := (slice_arc (q:=2) (k:=1) (by decide) hp ho (plane p hp ho).le f cap
    (cell f A ∪ cell f B) (fun _ hi _ hj _ hk => pair_line hi hj hk)).2 (by omega)
  rw [count,image_union] at res
  change Arc (cloud f A ∪ cloud f B) ∧ (cloud f A ∪ cloud f B).card = p+1 at res
  have le₁ : (cloud f A).card ≤ (cell f A).card := card_image_le
  have le₂ : (cloud f B).card ≤ (cell f B).card := card_image_le
  have u := card_union_le (cloud f A) (cloud f B)
  exact ⟨res.1,res.2,by omega,card_union_eq_card_add_card.mp (by omega)⟩

theorem no_square (hp : p.Prime) (large : 11 ≤ p) :
    ¬ HasCap (2*p) (2*p) (2*(p+1)) := by
  rintro ⟨f,cap⟩
  have ho : 2 < p := by omega
  let X := cloud f (0,0)
  let Y := cloud f (0,1)
  let Z := cloud f (1,0)
  obtain ⟨hxy,cxy,cx,dxy⟩ := pair_cloud hp ho cap (A:=(0,0)) (B:=(0,1)) (by decide)
  obtain ⟨hxz,cxz,_,dxz⟩ := pair_cloud hp ho cap (A:=(0,0)) (B:=(1,0)) (by decide)
  obtain ⟨_,_,cz,dzy⟩ := pair_cloud hp ho cap (A:=(1,0)) (B:=(0,1)) (by decide)
  have out : ¬ X ∪ Z ⊆ X ∪ Y := by
    intro sub
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Z.card from by unfold Z; omega)
    rcases mem_union.mp (sub (mem_union_right _ hz)) with hx|hy
    · exact disjoint_left.mp dxz hx hz
    exact disjoint_left.mp dzy hz hy
  have le := overlap hp ho (X ∪ Y) (X ∪ Z) hxy hxz cxy cxz.le
    (by rw [cxz]; omega) out
  have lower : X.card ≤ ((X ∪ Y) ∩ (X ∪ Z)).card := card_le_card
    (subset_inter (subset_union_left) (subset_union_left))
  rw [cxz] at le
  change 2*X.card = p+1 at cx
  omega

#print axioms no_square
end Torus.BinaryCases
