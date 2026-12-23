import TorusFiveArborPlateDemand
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

namespace Plate
open Torus.Tree
variable {i j l x y:ι} {S T U V:Finset ι} {α β γ μ ν ξ:ZMod 3} {f:ι→Point}

open Torus.Compression.SectionLine
variable {d:Option (ZMod 3)} {r:ZMod 3} {L:ℕ}

theorem rare (C:Cap 27 27 f) (H:22≤E.card) (d:Option (ZMod 3)) (x:ι):
    Rare (stripe E f d x) (first f d) (tag f d):=by
  intro i I j J w W D N R A B P Q
  obtain ⟨I₀,I₁⟩:=mem_stripe.mp I
  obtain ⟨J₀,J₁⟩:=mem_stripe.mp J
  obtain ⟨W₀,W₁⟩:=mem_stripe.mp W
  exact two_only C H I₀ J₀ W₀ D N R
    ((level_two d).mpr ⟨A,(tag_eq (I₁.trans J₁.symm)).mp P⟩)
    ((level_two d).mpr ⟨B,(tag_eq (I₁.trans W₁.symm)).mp Q⟩)

structure Peak (E:Finset ι) (f:ι→Point) (i:ι):Prop where
  cap:Cap 27 27 f
  size:22≤E.card
  inside:i∈E
  largest:∀j∈E,(box E f j).card≤(box E f i).card

theorem Peak.maximum (P:Peak E f i) (d:Option (ZMod 3)) (a:ZMod 3):
    (group (stripe E f d i) (first f d) a).card≤(box E f i).card:=by
  by_cases L:(group (stripe E f d i) (first f d) a).Nonempty
  · obtain ⟨j,J⟩:=L
    obtain ⟨V,Y⟩:=mem_group.mp J
    obtain ⟨T,D⟩:=mem_stripe.mp V
    have H:=P.largest j T
    rw [box_eq d j,stripe_eq D,Y] at H
    exact H
  simp [not_nonempty_iff_eq_empty.mp L]

theorem Peak.low (P:Peak E f i) (J:j∈box E f i) (K:w∈box E f i)
    (Q:LocalPair (first f d) (tag f d) j w):crossCount E f i d≤4:=by
  rw [box_eq d] at J K
  exact (rare P.cap P.size d i).low (projected P.cap d i) J K Q
    (by rw [←box_eq d];exact P.maximum d)

theorem Peak.bounds (P:Peak E f i):3≤(box E f i).card ∧ (box E f i).card≤8:=by
  have B:=demand P.cap P.inside (S:=∅) (empty_subset _) (by simp)
  have D (d:Option (ZMod 3)):crossCount E f i d≤2*(box E f i).card:=by
    let a:=residue (first f d) i
    have L:a≠a+1:=by simp
    have V:a+1≠a+2:=by simpa using (by decide:(1:ZMod 3)≠2)
    have T:a+2≠a:=by simpa using (by decide:(2:ZMod 3)≠0)
    rw [crossCount,other_eq _ _ L V T,two_mul]
    exact Nat.add_le_add (P.maximum _ _) (P.maximum _ _)
  have R:=sum_le_sum (s:=univ) (fun d _=>D d)
  rw [sum_const,card_univ,show Fintype.card (Option (ZMod 3))=4 by decide,smul_eq_mul] at R
  have L:=rooms E f i
  have:=P.size
  omega

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
