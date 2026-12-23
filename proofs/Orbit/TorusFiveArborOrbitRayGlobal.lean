import TorusFiveArborOrbitRayExclude

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type} [Fintype I] {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p}

open Ovals
variable [NeZero m] (H:Multi m n p d f) (hn:0<n) (sq:Squarefree m)
    (wide:OpenDigits m p d f)
include H hn sq wide

theorem global_shared:
    ∃T:Finset (XY p),p+1≤T.card+globalLoss m d ∧ ∀x:ZMod m,T⊆scene p f x:=by
  let U:=m.primeFactors.biUnion (fun q=>excluded m p q f)
  let W:=scene p f (0:ZMod m)
  have D:U.card≤∑q∈m.primeFactors,toll q*(d+m/q*2):=by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro q hq
    obtain ⟨pq,dv,_⟩:=Nat.mem_primeFactors.mp hq
    have:Fact (Nat.Prime q):=⟨pq⟩
    exact (excluded_control H hn sq wide dv).1
  have B:p+1≤W.card+d:=by
    rw [show W=scene p f (0:ZMod m) from rfl,(H.rows _).2.1]
    exact (H.rows _).2.2
  have E:=card_sdiff_add_card_inter W U
  have G:=card_le_card (inter_subset_right (s₁:=W) (s₂:=U))
  refine ⟨W\U,by unfold globalLoss;omega,?_⟩
  intro x z hz
  obtain ⟨w,e⟩:=mem_sdiff.mp hz
  let T (a:ℕ):=z∈scene p f (a:ZMod m)
  have R:Stays T m:=by
    intro i j ij
    unfold T
    rw [(ZMod.natCast_eq_natCast_iff i j m).mpr ij]
    exact id
  have step' (q:ℕ) (qp':Nat.Prime q) (dv:q∣m):∃r:ℕ,¬q∣r ∧ Stays T r:=by
    have:Fact (Nat.Prime q):=⟨qp'⟩
    obtain ⟨_,nd,J⟩:=excluded_control H hn sq wide dv
    have no:z∉excluded m p q f:=fun h=>e (mem_biUnion.mpr
      ⟨q,Nat.mem_primeFactors.mpr ⟨qp',dv,NeZero.ne m⟩,h⟩)
    exact ⟨m/q,nd,J z no⟩
  have J:=Stays.transitive (NeZero.pos m) R step' 0 x.val
  simp only [T,Nat.cast_zero,ZMod.natCast_zmod_val] at J
  exact J w

theorem global_labels:Labels m n (p+1-globalLoss m d):=by
  obtain ⟨T,large,hs⟩:=global_shared H hn sq wide
  apply Labels.mono (t:=T.card) _ (by omega)
  apply all_common (Tree.prime p) H.co f H.cap T rfl
  intro z hz i
  obtain ⟨l,hl,e⟩:=mem_image.mp (hs (i.val:ZMod m) hz)
  refine ⟨l,?_,e⟩
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  exact (mem_part.mp hl).2

end
end Torus.OrbitRay
