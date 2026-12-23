import TorusFivePeakFour
namespace Torus.Pencil.Fuse
open Finset

abbrev K:=ZMod 3
abbrev Map:=K→K→K
def size (e:Map) (i u:K) := #{j|e i j=u}
def same (e f:Map) (i u v:K) := #{j|e i j=u ∧ f i j=v}
def cross (e:Map) (i u:K) := size e (i+1) u + size e (i-1) u
def side (e:Map) (r i u:K) := size e (i+1) (u+r) + size e (i-1) (u-r)

variable {e f:Map} {i j k u v w r:K} {d R:ℕ}

theorem tri : (univ:Finset K).card=3:=by rw [card_univ,ZMod.card]
theorem bound (e:Map) (i u:K) : size e i u≤3 :=
  (card_filter_le _ _).trans tri.le

theorem held (e:Map) (i j:K) : 0<size e i (e i j) :=
  card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem holds (h:0<size e i u) : ∃j,e i j=u := by
  obtain ⟨j,h⟩:=card_pos.mp h
  exact ⟨j,(mem_filter.mp h).2⟩

theorem held_same (e f:Map) (i j:K) : 0<same e f i (e i j) (f i j) :=
  card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩

theorem same_le (e f:Map) (i u v:K) : same e f i u v≤size e i u :=
  card_le_card (fun _ h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩)

theorem split (e:Map) (i:K) (ne:u≠v) : size e i u+size e i v≤3 := by
  unfold size
  have H:Disjoint (univ.filter (fun j=>e i j=u)) (univ.filter (fun j=>e i j=v)) :=
    disjoint_left.mpr (fun _ h g=>ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2))
  rw [←card_union_of_disjoint H]
  exact (card_le_univ _).trans (ZMod.card 3).le

theorem split_same (e f:Map) (i u:K) (ne:v≠w) :
    same e f i u v+same e f i u w≤size e i u := by
  unfold same
  have H:Disjoint (univ.filter (fun j=>e i j=u ∧ f i j=v))
      (univ.filter (fun j=>e i j=u ∧ f i j=w)) :=
    disjoint_left.mpr (fun _ h g=>ne ((mem_filter.mp h).2.2.symm.trans (mem_filter.mp g).2.2))
  rw [←card_union_of_disjoint H]
  apply card_le_card
  intro j h
  rcases mem_union.mp h with h|h <;> exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩

theorem fill (g:∀j,e i j=u ∨ e i j=v) : 3≤size e i u+size e i v := by
  unfold size
  have M:(univ:Finset K)⊆(univ.filter (fun j=>e i j=u))∪(univ.filter (fun j=>e i j=v)):=by
    intro j _
    simpa using g j
  exact tri.ge.trans ((card_le_card M).trans (card_union_le _ _))

theorem third : ∀u v w z:K,u≠v→u≠w→v≠w→z≠w→z=u ∨ z=v:=by decide +kernel
theorem sides : ∀u w r:K,r≠0→u≠w→(u+r≠w ∧ u≠u+r)∨(u-r≠w ∧ u≠u-r):=by decide +kernel

theorem adjacent (miss:∀i j,e i j≠w) (h:u≠w) (hr:r≠0) :
    3≤size e (i+1) u+side e r i u ∨ 3≤size e (i-1) u+side e r i u := by
  unfold side
  rcases sides u w r hr h with ⟨n,k⟩|⟨n,k⟩
  · have H:=fill (e:=e) (i:=i+1) (fun j=>third _ _ _ _ k h n (miss _ _))
    left;omega
  · have H:=fill (e:=e) (i:=i-1) (fun j=>third _ _ _ _ k h n (miss _ _))
    right;omega

#print axioms adjacent

end Torus.Pencil.Fuse
