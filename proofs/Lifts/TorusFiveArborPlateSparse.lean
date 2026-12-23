import TorusFiveArborPlateTriangle
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

namespace Plate
open Torus.Tree
variable {i j l x y:ι} {S T U V:Finset ι} {α β γ μ ν ξ:ZMod 3} {f:ι→Point}

theorem small_tag (C:Clear 3 2 F G E)
    (Q:α≠β) (D:β≠γ) (V:γ≠α)
    (A:2≤(fanline E F G α μ ν).card)
    (B:(fanline E F G β μ ν).card≤2) (M:(fanline E F G γ μ ν).card≤2):
    (fanline E F G β μ ν).card+(fanline E F G γ μ ν).card≤2:=by
  by_cases X:(fanline E F G β μ ν).card=0
  · omega
  by_cases Y:(fanline E F G γ μ ν).card=0
  · omega
  have K:=C.reduce (k:=1) (t₀:=μ.val) (c₀:=ν.val)
    (I:=E.filter (fun x=>On 3 1 F G x μ.val ν.val)) (filter_subset _ _)
    (fun _ T=>(mem_filter.mp T).2)
  have L:=three ι 1 K (fanline_fixed E F G α μ ν) (fanline_fixed E F G β μ ν)
    (fanline_fixed E F G γ μ ν) (fanline_sub _ _ _ _ _ _) (fanline_sub _ _ _ _ _ _)
    (fanline_sub _ _ _ _ _ _) (card_pos.mp (by omega)) (card_pos.mp (by omega))
    (card_pos.mp (by omega)) Q D V
  change _≤4 at L
  omega

theorem fanline_sum (E:Finset ι) (F G:ι→ℤ) (ξ:ZMod 3) (D:α≠β):
    (∑t:ZMod 3,(fanline E F G β t (ξ-t*α)).card)=(group E F β).card:=by
  let L:=fun i:ι=>(residue G i-ξ)/(β-α)
  have B (t:ZMod 3):fanline E F G β t (ξ-t*α)=(group E F β).filter fun i=>L i=t:=by
    ext i
    rw [fanline,mem_group,mem_filter]
    unfold L
    rw [div_eq_iff (sub_ne_zero.mpr D.symm)]
    apply and_congr_right
    intro _
    constructor <;>intro W <;>linear_combination W
  simp_rw [B]
  exact (card_eq_sum_card_fiberwise (fun i (_:i∈group E F β)=>mem_univ (L i))).symm

def smallSide (E:Finset ι) (F G:ι→ℤ) (β:ZMod 3):Prop:=
  ∀ξ:ZMod 3,(group (group E F β) G ξ).card≤2

theorem LocalPair.sparse (D:LocalPair F G i j) (C:Clear 3 2 F G E) (I:i∈E) (J:j∈E)
    (P:residue F i=α) (Q:α≠β) (R:β≠γ) (V:γ≠α)
    (B:smallSide E F G β) (M:smallSide E F G γ):
    (group E F β).card+(group E F γ).card≤4:=by
  let a:=residue G i
  let S:=fun b t:ZMod 3=>fanline E F G b t (a-t*α)
  let t₀:=direction F G i j
  have U (b:ZMod 3) (N:α≠b):S b t₀=∅:=by
    apply eq_empty_of_forall_notMem
    intro x X
    obtain ⟨Y,L⟩:=mem_group.mp X
    obtain ⟨T,K⟩:=mem_group.mp Y
    apply D.ban C I J T (by rwa [P,K]) (rfl:direction F G i j=t₀)
    rw [K,L,P]
    unfold a
    ring
  have W (t:ZMod 3):2≤(S α t).card:=by
    have L:({i,j}:Finset ι)⊆S α t:=by
      simp only [S,fanline,insert_subset_iff,singleton_subset_iff,mem_group,P,
        ←D.tag,←D.col,sub_add_cancel,I,J,a,and_self]
    simpa [D.ne] using card_le_card L
  rw [←fanline_sum E F G a Q,←fanline_sum E F G a V.symm,←sum_add_distrib]
  change ∑t:ZMod 3,((S β t).card+(S γ t).card)≤4
  rw [←add_sum_erase _ _ (mem_univ t₀),U _ Q,U _ V.symm,card_empty,zero_add,zero_add]
  have L:=sum_le_sum (s:=univ.erase t₀)
    (fun t _=>small_tag C Q R V (W t) (B _) (M _))
  simpa [S,card_erase_of_mem (mem_univ t₀),ZMod.card] using L

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
