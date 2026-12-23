import TorusFiveArborPlatePeak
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

open Torus.Compression.Sums

theorem threeBound (C:Clear 3 2 F G E)
    (Q:α≠β) (D:β≠γ) (V:γ≠α)
    (A:3≤(group E F α).card) (B:(group E F α).card≤5)
    (M:(group E F β).card≤(group E F α).card)
    (N:(group E F γ).card≤(group E F α).card):
    (group E F β).card+(group E F γ).card≤7:=by
  by_contra! L
  have K:Rounded 3 2 (group E F α).card (group E F β).card (group E F γ).card:=by
    apply (Build.exact_sizes (by decide:2<3) (by omega) (by omega) (by omega)).mp
    exact ⟨ι,F,G,_,_,_,E,α,β,γ,C,fun _ X=>(mem_group.mp X).2,fun _ X=>(mem_group.mp X).2,
      fun _ X=>(mem_group.mp X).2,filter_subset _ _,filter_subset _ _,filter_subset _ _,
      rfl,rfl,rfl,Q,D,V⟩
  obtain ⟨d,X,T⟩:=K
  interval_cases d <;>norm_num at T <;>omega

theorem Peak.bound (P:Peak E f i) (d:Option (ZMod 3)):
    crossCount E f i d≤2*(box E f i).card:=by
  let a:=residue (first f d) i
  have L:a≠a+1:=by simp
  have V:a+1≠a+2:=by simpa using (by decide:(1:ZMod 3)≠2)
  have T:a+2≠a:=by simpa using (by decide:(2:ZMod 3)≠0)
  rw [crossCount,other_eq _ _ L V T,two_mul]
  exact Nat.add_le_add (P.maximum _ _) (P.maximum _ _)

theorem Peak.seven (P:Peak E f i) (Q:(box E f i).card≤5) (d:Option (ZMod 3)):
    crossCount E f i d≤7:=by
  let a:=residue (first f d) i
  have L:a≠a+1:=by simp
  have V:a+1≠a+2:=by simpa using (by decide:(1:ZMod 3)≠2)
  have T:a+2≠a:=by simpa using (by decide:(2:ZMod 3)≠0)
  rw [crossCount,other_eq _ _ L V T]
  apply threeBound (projected P.cap d i) L V T
  · rw [←box_eq d];exact P.bounds.1
  · rw [←box_eq d];exact Q
  · rw [←box_eq d];exact P.maximum _ _
  · rw [←box_eq d];exact P.maximum _ _

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
