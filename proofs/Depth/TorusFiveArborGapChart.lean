import TorusFiveArborGapChord
namespace Torus.ArcGap
open Finset TangentProof
variable {p:ℕ} [Fact p.Prime] {S:Finset (XY p)} {O u v w:XY p}
local notation "K" => ZMod p
noncomputable section

def Complete (S:Finset (XY p)):Prop:=∀z,z∉S → ¬Arc (insert z S)

theorem Quadratic.chart (Q:Quadratic S O) (H:Arc S) (A:O∈S) (maximal:Complete S):
    ∃C:Chart S,C.O=O:=by
  let Y:=fun z=>(1-Q.b*Q.X z-Q.c*Q.W z)/Q.a
  have ha:=Q.nonzero
  have bridge (z):Q.X z^2=Q.W z*Y z ↔ Q.on z:=by
    unfold Y Quadratic.on Surface
    constructor
    · intro E
      field_simp at E
      linear_combination -E
    intro E
    field_simp
    linear_combination -E
  have span (f:XY p→K) (h:Form f):∃a b c:K,∀z,f z=a*Q.W z+b*Q.X z+c*Y z:=by
    obtain ⟨a,b,G⟩:=Q.frame.expand _ h
    refine ⟨a+f O*Q.c,b+f O*Q.b,f O*Q.a,fun z=>?_⟩
    rw [G z]
    unfold Y
    field_simp
    ring
  refine ⟨⟨O,A,Q.W,Q.X,Y,fun z=>Q.X z/Q.W z,fun z h w=>Q.nz z (mem_erase.mpr ⟨w,h⟩),?_,?_,
    fun i hi e j hj l V=>Q.frame.inject H A Q.nz (mem_erase.mpr ⟨e,hi⟩) (mem_erase.mpr ⟨l,hj⟩) V,
    span,?_⟩,rfl⟩
  · intro z h w
    exact (mul_div_cancel₀ _ (Q.nz z (mem_erase.mpr ⟨w,h⟩))).symm
  · intro z h w
    have N:=Q.nz z (mem_erase.mpr ⟨w,h⟩)
    have E:=(bridge z).mpr (Q.eq z h)
    field_simp
    linear_combination -E
  intro z h E
  apply maximal z h
  apply Q.arc
  intro u U
  rcases mem_insert.mp U with rfl|V
  · exact (bridge _).mp (sub_eq_zero.mp E)
  exact Q.eq _ V

structure Anchor (S:Finset (XY p)):Prop where
  arc : Arc S
  lo : p≤S.card
  hi : S.card≤p+1
  all : ∀O∈S,∃C:Chart S,C.O=O
  close : ∀B:Finset (XY p),Arc B → S⊆B → B.card≤p+1 → B⊆S

theorem anchor_full (large:7≤p) (H:Arc S) (N:S.card=p+1):Anchor S:=by
  refine ⟨H,by omega,N.le,?_,?_⟩
  · intro O U
    obtain ⟨T⟩:=tangents (d:=1) (Fact.out:p.Prime) (by omega) H (by omega) (by omega)
    exact Torus.chart (Fact.out:p.Prime) (by omega) H N T O U
  intro B _ E L
  exact (eq_of_subset_of_card_le E (by omega)).symm.subset

theorem anchor_extend (large:7≤p) (H:Arc S) (N:p≤S.card) (M:S.card≤p+1):
    ∃T:Finset (XY p),S⊆T ∧ Anchor T:=by
  by_cases E:S.card=p+1
  · exact ⟨S,Subset.rfl,anchor_full large H E⟩
  have c:S.card=p:=by omega
  by_cases W:Complete S
  · refine ⟨S,Subset.rfl,H,N,M,?_,?_⟩
    · intro O h
      obtain ⟨Q⟩:=arc_quadratic large H c h
      exact Q.chart H h W
    intro B A R _ z Z
    by_contra K₁
    have J:insert z S⊆B:=insert_subset Z R
    exact W z K₁ (fun x hx y hy w hw=>A _ (J hx) _ (J hy) _ (J hw))
  unfold Complete at W
  push Not at W
  obtain ⟨z,Z,T⟩:=W
  exact ⟨insert z S,subset_insert _ _,anchor_full large T (by rw [card_insert_of_notMem Z,c])⟩

#print axioms anchor_extend

end
end Torus.ArcGap
