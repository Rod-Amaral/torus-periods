import TorusFiveArborGridPay
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

namespace Grid
variable {Y:ℕ→ZMod 3} {D E R S₁ T₁ W:ZMod 3}

theorem Board.inner_bound (H:Board m z) (X:x<3^(m+1)) (i:ZMod 3):
    ∑u∈range (3^(m+1)),payment m z (put i x) (put i u)≤3^(m+1):=by
  let W (j:ZMod 3):=∑u∈range (3^(m+1)),payment m z (put i x) (put j u)
  have V:=H.capacity (put_lt i X)
  rw [sum_digits] at V
  change (∑j:ZMod 3,W j)≤_ at V
  have B:2*3^(m+1)≤∑j∈univ.erase i,W j:=by
    have Q:2*3^(m+1)=∑_j∈univ.erase i, ∑_u∈range (3^(m+1)),(1:ℕ):=by
      simp [card_erase_of_mem (mem_univ i),ZMod.card]
    rw [Q]
    exact sum_le_sum fun _ J=>sum_le_sum fun _ U=>H.outer X (mem_range.mp U) (mem_erase.mp J).1
  rw [←add_sum_erase _ _ (mem_univ i)] at V
  change W i≤_
  omega

theorem Board.bound (H:Board m z) (X:x∈cell m (color m z) I A):
    #((cell m (color m z) I A).filter fun (u:ℕ)=>(u:ZMod 3)≠x)≤3^m:=by
  let S:=(cell m (color m z) I A).filter fun (u:ℕ)=>(u:ZMod 3)≠x
  obtain ⟨W,T⟩:=mem_filter.mp X
  have Q:3*S.card≤∑u∈S,payment m z (put I x) (put I u):=by
    rw [mul_comm,←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro u U
    obtain ⟨Y,N⟩:=mem_filter.mp U
    obtain ⟨D,E⟩:=mem_filter.mp Y
    exact H.inner (mem_range.mp W) (mem_range.mp D) N (E.trans T.symm)
  have V:S⊆range (3^(m+1)):=(filter_subset _ _).trans (cell_sub _ _ _ _)
  have B:=Q.trans ((sum_le_sum_of_subset V).trans (H.inner_bound (mem_range.mp W) I))
  rw [pow_succ'] at B
  exact Nat.le_of_mul_le_mul_left B (by decide)

theorem slice_size (m:ℕ) (I:ZMod 3):
    #((range (3^(m+1))).filter fun (x:ℕ)=>(x:ZMod 3)=I)=3^m:=by
  rw [card_filter,sum_digits]
  simp [put_cast]

theorem Board.less (H:Board m z)
    (X:x∈cell m (color m z) I A) (U:u<3^(m+1)) (N:color m z (put I u)≠A)
    (D:(u:ZMod 3)=x):(cell m (color m z) I A).card<2*3^m:=by
  let S:=cell m (color m z) I A
  let T:=S.filter fun (v:ℕ)=>(v:ZMod 3)=x
  let V:=(range (3^(m+1))).filter fun (v:ℕ)=>(v:ZMod 3)=x
  have P:T⊂V:=by
    apply ssubset_iff_of_subset (filter_subset_filter _ (cell_sub _ _ _ _)) |>.mpr
    exact ⟨u,mem_filter.mpr ⟨mem_range.mpr U,D⟩,fun L=>N (mem_filter.mp (mem_filter.mp L).1).2⟩
  have L:=card_lt_card P
  have W:V.card=3^m:=slice_size _ _
  have B:=H.bound X
  have E:=card_filter_add_card_filter_not (s:=S) (fun (v:ℕ)=>(v:ZMod 3)=x)
  change T.card+_ = S.card at E
  change #(S.filter fun (v:ℕ)=>¬(v:ZMod 3)=x)≤3^m at B
  change S.card<_
  omega

end Grid

end Three

end Last

end Torus.Chain.Canopy
