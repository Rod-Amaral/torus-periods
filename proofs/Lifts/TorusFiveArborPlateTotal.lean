import TorusFiveArborPlateSparse
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

namespace Plate
open Torus.Tree
variable {i j l x y:ι} {S T U V:Finset ι} {α β γ μ ν ξ:ZMod 3} {f:ι→Point}

def other (E:Finset ι) (F:ι→ℤ) (a:ZMod 3):Finset ι:=E.filter fun i=>residue F i≠a

theorem mem_other : i∈other E F α ↔ i∈E ∧ residue F i≠α:=mem_filter

theorem other_eq (E:Finset ι) (F:ι→ℤ) (Q:α≠β) (D:β≠γ) (V:γ≠α):
    (other E F α).card=(group E F β).card+(group E F γ).card:=by
  have P:Disjoint (group E F β) (group E F γ):=disjoint_left.mpr
    fun _ X Y=>D ((mem_group.mp X).2.symm.trans (mem_group.mp Y).2)
  rw [←card_union_of_disjoint P]
  congr 1
  ext i
  simp only [mem_other,mem_union,mem_group]
  rcases all_three Q D V (residue F i) with T|T|T <;>simp [T,Q,Q.symm,D,D.symm,V,V.symm]

theorem total (C:Clear 3 2 F G E) (I:i∈group E F α):
    (other E F α).card+(∑v∈(group E F α).erase i,cost F G i v)≤9:=by
  obtain ⟨X,P⟩:=mem_group.mp I
  have L:(other E F α).card=∑v∈other E F α,cost F G i v:=by
    rw [sum_congr rfl (g:=fun _=>1) (fun v V=>cost_one G
      (show residue F i≠residue F v by rw [P];exact (mem_other.mp V).2.symm))]
    simp
  have D:Disjoint (other E F α) ((group E F α).erase i):=disjoint_left.mpr
    fun _ Y Z=>(mem_other.mp Y).2 (mem_group.mp (mem_erase.mp Z).2).2
  have Y:other E F α ∪ (group E F α).erase i ⊆ E.erase i:=by
    intro x U
    rcases mem_union.mp U with A|B
    · obtain ⟨T,N⟩:=mem_other.mp A
      exact mem_erase.mpr ⟨fun Q=>N (Q.symm ▸ P),T⟩
    obtain ⟨M,V⟩:=mem_erase.mp B
    exact mem_erase.mpr ⟨M,(mem_group.mp V).1⟩
  rw [L,←sum_union D]
  exact (sum_le_sum_of_subset Y).trans (covered C X)

theorem enough (C:Clear 3 2 F G E) (I:i∈group E F α)
    (J:j∈group E F α) (W:w∈group E F α)
    (D:LocalPair F G i j) (N:LocalPair F G i w) (R:j≠w):
    (other E F α).card≤3:=by
  have V:({j,w}:Finset ι)⊆(group E F α).erase i:=by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_erase.mpr ⟨D.ne.symm,J⟩,mem_erase.mpr ⟨N.ne.symm,W⟩⟩
  have B:=sum_le_sum_of_subset (f:=cost F G i) V
  rw [sum_pair R,cost_three D.col D.tag D.apart,cost_three N.col N.tag N.apart] at B
  have:=total C I
  omega

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
