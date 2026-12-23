import TorusFiveFairFar
namespace Torus.Duplex.Fair
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod 3} {x y:ZMod 2}

open Tall
variable {F:Board a b t} {T:Finset (Fin t)}

def Board.Sync (F:Board a b t) (T:Finset (Fin t)) (d:ℕ) :=
  ∀ i:Ix t, i.1 ∈ T → ∀ j:Ix t, j.1 ∈ T → F.h i ≡ F.h j [ZMOD (2^d:ℕ)]

def Board.bit (F:Board a b t) (d:ℕ) (i:Fin t) (u:ZMod 3) : ZMod 2 :=
  dig 2 (2^d) (F.h (i,0,u))

def Board.tag (F:Board a b t) (d:ℕ) (i:Ix t) :=
  i.2.1 - F.bit d i.1 i.2.2

theorem Board.Sync.matching (hs:F.Sync T d) (big:3≤T.card) (lt:d<a)
    (i:Ix t) (h:i.1∈T) : dig 2 (2^d) (F.h i)=F.bit d i.1 i.2.2 := by
  let e := (equivFinOfCardEq (s:=T) rfl).symm
  let ev := ZMod.finEquiv 2
  let g (l:Fin T.card × Fin (2^1)) : Ix t := ((e l.1).val,ev l.2,i.2.2)
  have ig : Function.Injective g := fun _ _ he =>
    Prod.ext (e.injective (Subtype.ext (Prod.mk.inj he).1)) (ev.injective (Prod.mk.inj (Prod.mk.inj he).2).1)
  let G (l:Fin T.card × Fin (2^1)) := loc (ev l.2) (F.h (g l)/(2^d:ℕ))
  have C : Separate (2^1) (2^(a-d)) G := by
    intro l j k lj lk jk L
    have H := raise (hs (g j) (e j.1).property (g l) (e l.1).property)
      (hs (g k) (e k.1).property (g l) (e l.1).property) L
    rw [←pow_add,Nat.add_sub_of_le lt.le] at H
    obtain ⟨r,s,z⟩ := F.ok (g l) (g j) (g k) (ig.ne lj) (ig.ne lk) (ig.ne jk)
      H (vertical i.2.2 _ _ _)
    exact ⟨fun h => r (congrArg (fun z => (e z).val) h),
      fun h => s (congrArg (fun z => (e z).val) h),fun h => z (congrArg (fun z => (e z).val) h)⟩
  have W := common_digit Nat.prime_two Nat.one_pos big C (e.symm ⟨i.1,h⟩)
    (ev.symm 0) (ev.symm i.2.1)
  rw [←ZMod.intCast_eq_intCast_iff] at W
  simpa [G,loc,g,Board.bit,dig] using W

theorem Board.Sync.section (hs:F.Sync T d) (big:3≤T.card) (lt:d<a)
    (i j k:Ix t) (hi:i.1∈T) (hj:j.1∈T) (hk:k.1∈T)
    (e:F.tag d i = F.tag d j) (f:F.tag d i = F.tag d k) :
    Line 2 (2^a) (loc i.2.1 (F.h i)) (loc j.2.1 (F.h j)) (loc k.2.1 (F.h k)) := by
  unfold Board.tag at e f
  apply ray (c:=1) (hs j hj i hi) (hs k hk i hi)
  · rw [hs.matching big lt i hi,hs.matching big lt j hj]
    linear_combination -e
  rw [hs.matching big lt i hi,hs.matching big lt k hk]
  linear_combination -f

theorem switch (x y r s:ZMod 2) : x≠y → (x-r≠y-s ↔ r=s) := by
  revert x y r s
  decide

theorem Board.Sync.follow (hs:F.Sync T d) (big:3≤T.card) (lt:d<a)
    {i j:Fin t} {z:ZMod 2} (xy:x≠y) (ij:i≠j) (hi:i∈T) (hj:j∈T)
    (a1:F.Solid (i,x)) (a2:F.Solid (j,z)) (a3:F.Solid (i,y))
    (out:F.Out (i,x) (j,z) (i,y)) (same:x-F.bit d i u = z-F.bit d j u) :
    ∀ w,F.bit d i u = F.bit d i w := by
  intro w
  apply (switch x y _ _ xy).mp
  intro e
  have L := hs.section big lt (i,x,u) (j,z,u) (i,y,w) hi hj hi same e
  exact (F.ok _ _ _ (by simp [ij]) (by simp [xy]) (by simp [Ne.symm ij]) L
    (out.line a1 a2 a3 u w)).2.1 rfl

#print axioms Board.Sync.follow
end Torus.Duplex.Fair
