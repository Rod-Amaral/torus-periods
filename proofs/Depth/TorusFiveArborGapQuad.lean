import TorusFiveArborGapScale
namespace Torus.ArcGap
open Finset TangentProof
variable {p:ℕ} [Fact p.Prime] {S:Finset (XY p)} {O u v w:XY p}
local notation "K" => ZMod p
noncomputable section

variable {W X:XY p→ZMod p}

structure Quadratic (S:Finset (XY p)) (O:XY p) where
  W : XY p→K
  X : XY p→K
  frame : Frame O W X
  wform : Form W
  xform : Form X
  nz : ∀z∈S.erase O,W z≠0
  a : K
  b : K
  c : K
  nonzero : a≠0
  eq : ∀z∈S,W z=a*X z^2+b*X z*W z+c*W z^2

theorem Frame.quadratic (F:Frame O W X) (U:Form W) (V:Form X)
    (N:∀z∈S.erase O,W z≠0) (H:Shape (axis S O W X) (depth S O W)):
    Nonempty (Quadratic S O):=by
  obtain ⟨a,b,c,A,L⟩:=H
  refine ⟨⟨W,X,F,U,V,N,a,b,c,A,?_⟩⟩
  intro z Z
  by_cases E:z=O
  · simp [E,F.vanish]
  have J:=L ⟨z,mem_erase.mpr ⟨E,Z⟩⟩
  change (W z)⁻¹=a*(X z/W z)^2+b*(X z/W z)+c at J
  have K₀:=N z (mem_erase.mpr ⟨E,Z⟩)
  field_simp at J
  linear_combination J

theorem arc_quadratic (large:7≤p) (H:Arc S) (N:S.card=p) (A:O∈S):
    Nonempty (Quadratic S O):=by
  have size:7≤Fintype.card K:=by rwa [ZMod.card]
  have two:(2:K)≠0:=by
    have nd:¬p∣2:=fun d=>by have:=Nat.le_of_dvd (by decide:0<2) d;omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  obtain ⟨m,n,B,U⟩:=pairLines H N A
  let W:=ev O m
  let X:=ev O n
  have F:Frame O W X:=frame_ev O m n B
  have L (z) (Z:z∈S.erase O):W z≠0 ∧ X z≠0:=by
    have T:=pairNZ H A (mem_erase.mp Z).2 (mem_erase.mp Z).1.symm
    rw [U] at T
    exact ⟨fun e=>T (by rw [show ev O m z=0 from e,mul_zero,zero_mul]),
      fun e=>T (by rw [show ev O n z=0 from e,mul_zero])⟩
  have C:=fun z h=>(L z h).1
  have D:=fun z h=>(L z h).2
  have G:=F.graph H A N C D
  have R:=F.lift (by omega) H N A C U
  rcases R.finish G size two (scaled_sym (by omega) H N W) with T|T
  · exact F.quadratic (ev_form O m) (ev_form O n) C T
  apply F.swap.quadratic (ev_form O n) (ev_form O m) D
  obtain ⟨a,b,c,Q,Z⟩:=T
  refine ⟨a,b,c,Q,fun i=>?_⟩
  have E:=Z i
  have V:=C i.val i.property
  have Y:=D i.val i.property
  dsimp only [depth,axis] at E ⊢
  rw [inv_div,show (W i.val)⁻¹/(X i.val/W i.val)=(X i.val)⁻¹ from by field_simp] at E
  exact E

#print axioms arc_quadratic

end
end Torus.ArcGap
