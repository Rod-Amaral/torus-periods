import TorusFiveArborPlateTotal
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

namespace Plate
open Torus.Tree
variable {i j l x y:ι} {S T U V:Finset ι} {α β γ μ ν ξ:ZMod 3} {f:ι→Point}

def Rare (E:Finset ι) (F G:ι→ℤ):Prop:=
  ∀i∈E,∀j∈E,∀w∈E,i≠j → i≠w → j≠w →
    depth F i=depth F j → depth F i=depth F w →
    residue G i=residue G j → residue G i=residue G w → False

theorem Rare.small (K:Rare E F G) (C:Clear 3 2 F G E)
    (Q:4≤(other E F α).card):smallSide E F G α:=by
  intro t
  by_contra! L
  obtain ⟨i,j,w,I,J,W,D,N,R⟩:=two_lt_card_iff.mp L
  have P {x y:ι} (X:x∈group (group E F α) G t) (Y:y∈group (group E F α) G t)
      (V:depth F x≠depth F y):LocalPair F G x y:=by
    obtain ⟨A,B⟩:=mem_group.mp X
    obtain ⟨M,U⟩:=mem_group.mp Y
    exact ⟨(mem_group.mp A).2.trans (mem_group.mp M).2.symm,B.trans U.symm,V⟩
  have U {x y z:ι} (X:x∈group (group E F α) G t) (Y:y∈group (group E F α) G t)
      (Z:z∈group (group E F α) G t) (T:y≠z) (A:depth F x≠depth F y):
      depth F x=depth F z:=by
    by_contra B
    exact (by omega:(other E F α).card>3).not_ge (enough C (mem_group.mp X).1
      (mem_group.mp Y).1 (mem_group.mp Z).1 (P X Y A) (P X Z B) T)
  have V:depth F i=depth F j:=by
    by_contra B
    exact B ((U I J W R B).trans (U J I W N (Ne.symm B)).symm)
  have X:depth F i=depth F w:=by
    by_contra B
    exact B (V.trans (U W I J D (Ne.symm B)).symm)
  obtain ⟨U₁,B₁⟩:=mem_group.mp I
  obtain ⟨U₂,B₂⟩:=mem_group.mp J
  obtain ⟨U₃,B₃⟩:=mem_group.mp W
  exact K i (mem_group.mp U₁).1 j (mem_group.mp U₂).1 w (mem_group.mp U₃).1
    D N R V X (B₁.trans B₂.symm) (B₁.trans B₃.symm)

theorem Rare.low (K:Rare E F G) (C:Clear 3 2 F G E)
    (I:i∈group E F α) (J:j∈group E F α) (W:LocalPair F G i j)
    (B:∀a:ZMod 3,(group E F a).card≤(group E F α).card):
    (other E F α).card≤4:=by
  by_contra! D
  let β:=α+1
  let γ:=α+2
  have P:α≠β:=by simp [β]
  have V:β≠γ:=by simpa [β,γ] using (by decide:(1:ZMod 3)≠2)
  have T:γ≠α:=by simpa [γ] using (by decide:(2:ZMod 3)≠0)
  rw [other_eq E F P V T] at D
  have X:4≤(other E F β).card:=by
    rw [other_eq E F V T P]
    have:=B β;omega
  have Y:4≤(other E F γ).card:=by
    rw [other_eq E F T P V]
    have:=B γ;omega
  exact D.not_ge (W.sparse C (mem_group.mp I).1 (mem_group.mp J).1 (mem_group.mp I).2 P V T
    (K.small C X) (K.small C Y))

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
