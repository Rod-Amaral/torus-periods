import TorusFiveArborTangentColumn
namespace Torus.Chain.Canopy.Tangent
open Finset Torus.Tree
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}
variable {A : Finset (ZMod p × ZMod p)}
noncomputable section
open Torus.Chain.Canopy.Last Torus.Pencil Torus.Square
variable {G : ℕ → ZMod p → ZMod p} {u v : ℕ} {r b : ZMod p}

def shades (f : F → F) := univ.image f
def tones (m : ℕ) (G : ℕ → F → F) := (range (p^m)).biUnion fun u => shades (G u)
def family (m : ℕ) (G : ℕ → F → F) (i : F) := tones m (branch G i)

theorem mem_tones :
    x ∈ tones m G ↔ ∃ u < p^m, ∃ a : F, G u a = x := by
  simp [tones,shades]

theorem unite (m : ℕ) (G : ℕ → F → F) : univ.biUnion (family m G) = tones (m+1) G := by
  ext x
  simp only [mem_biUnion,mem_univ,true_and,family,mem_tones]
  constructor
  · rintro ⟨i,u,U,a,H⟩
    exact ⟨put i u,put_lt i U,a,H⟩
  rintro ⟨u,U,a,H⟩
  obtain ⟨i,u,V,rfl⟩ := breakdown U
  exact ⟨i,u,V,a,H⟩

theorem on_path (X : u < p^m) : shades (G u) ⊆ tones m G :=
  subset_biUnion_of_mem (fun v => shades (G v)) (mem_range.mpr X)

theorem in_union (i : F) : family m G i ⊆ tones (m+1) G := by
  rw [←unite]
  exact subset_biUnion_of_mem _ (mem_univ _)

def free (m j : ℕ) (G : ℕ → F → F) (u : ℕ) (x r : F) : Prop :=
  ∀ v < p^m, ∀ b : F, b ≠ 0 → Shift p j u v b → ∀ y, G v y ≠ x+r*b

def options (m : ℕ) (G : ℕ → F → F) (u : ℕ) (x : F) :=
  (range m ×ˢ slopes p).filter (fun w => free m w.1 G u x w.2)

def fee (m : ℕ) (G : ℕ → F → F) (u : ℕ) :=
  ∑ x ∈ shades (G u), (options m G u x).card

theorem opt {w : ℕ × F} :
    w ∈ options m G u x ↔ w.1<m ∧ w.2≠0 ∧ free m w.1 G u x w.2 := by
  simp [options,slopes,and_assoc]

theorem high (H : (j+1,r) ∈ options (m+1) G (put i u) x) :
    (j,r) ∈ options m (branch G i) u x := by
  obtain ⟨J,R,F'⟩ := opt.mp H
  refine opt.mpr ⟨Nat.lt_of_succ_lt_succ J,R,?_⟩
  exact fun v V b N D y => F' (put i v) (put_lt i V) b N (D.put_same i) y

theorem zero (X : u < p^m) (Q : x ∈ shades (G (put i u)))
    (H : (0,r) ∈ options (m+1) G (put i u) x) :
    (x,r) ∈ allow (family m G) i := by
  obtain ⟨_,R,F'⟩ := opt.mp H
  apply mem_allow.mpr
  refine ⟨on_path (G:=branch G i) X Q,R,?_⟩
  intro l L D
  obtain ⟨v,V,y,Y⟩ := mem_tones.mp D
  exact F' _ (put_lt l V) _ (sub_ne_zero.mpr L) (Shift.put_diff _ _ _ _) y Y

theorem next_bound (X : u < p^m) (Q : x ∈ shades (G (put i u))) :
    #(options (m+1) G (put i u) x) ≤ #(options m (branch G i) u x) +
      #((allow (family m G) i).filter (fun w => w.1=x)) := by
  let W := options (m+1) G (put i u) x
  rw [←card_filter_add_card_filter_not (s:=W) (fun w => w.1 ≠ 0)]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn (fun w => (w.1-1,w.2))
    · rintro ⟨j,r⟩ L
      obtain ⟨H,N⟩ := mem_filter.mp L
      cases j with
      | zero => exact (N rfl).elim
      | succ j => exact high H
    rintro ⟨j,r⟩ L ⟨k,s⟩ J E
    obtain ⟨A,B⟩ := Prod.mk.inj E
    have N : j ≠ 0 := (mem_filter.mp L).2
    have M : k ≠ 0 := (mem_filter.mp J).2
    exact Prod.ext (show j=k by change j-1=k-1 at A;omega) B
  apply card_le_card_of_injOn (fun w => (x,w.2))
  · rintro ⟨j,r⟩ L
    obtain ⟨H,N⟩ := mem_filter.mp L
    have E : j=0 := not_not.mp N
    subst j
    exact mem_filter.mpr ⟨zero X Q H,rfl⟩
  rintro ⟨j,r⟩ L ⟨k,s⟩ J E
  have N : j = 0 := not_not.mp (mem_filter.mp L).2
  have M : k = 0 := not_not.mp (mem_filter.mp J).2
  exact Prod.ext (N.trans M.symm) (Prod.mk.inj E).2

theorem step (X : u < p^m) :
    fee (m+1) G (put i u) ≤ fee m (branch G i) u + #(allow (family m G) i) := by
  have K := sum_le_sum (s:=shades (G (put i u))) (fun _ Q => next_bound X Q)
  rw [sum_add_distrib] at K
  apply K.trans
  apply Nat.add_le_add_left
  apply (sum_le_sum_of_subset (subset_univ _)).trans
  exact le_of_eq (card_eq_sum_card_fiberwise (fun v _ => mem_univ v.1)).symm

#print axioms step
end
end Torus.Chain.Canopy.Tangent
