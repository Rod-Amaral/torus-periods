import TorusFiveArborGapLift
namespace Torus.ArcGap
open Finset TangentProof
variable {p:ℕ} [Fact p.Prime] {S:Finset (XY p)} {O u v w:XY p}
local notation "K" => ZMod p
noncomputable section

variable {W X:XY p→ZMod p}

def scaled (S:Finset (XY p)) (O:XY p) (W:XY p→K) (i j:↥(S.erase O)):K:=
   -TangentProof.norm S O * pairForm S i.val j.val / (W i.val^2 * W j.val^2)

theorem scaled_sym (large:2<p) (H:Arc S) (N:S.card=p) (W:XY p→K) (i j:↥(S.erase O)):
    scaled S O W i j+scaled S O W j i=0:=by
  have E:=pairSkew large H N (mem_erase.mp i.property).2 (mem_erase.mp j.property).2
  unfold scaled
  rw [mul_comm (W j.val^2) (W i.val^2),←add_div,←mul_add,E,mul_zero,zero_div]

theorem Frame.lift (F:Frame O W X) (large:2<p) (H:Arc S) (N:S.card=p) (A:O∈S)
    (nz:∀z∈S.erase O,W z≠0)
    (U:∀v,pairForm S O v=(TangentProof.norm S O)⁻¹*W v*X v):
    Lifted (axis S O W X) (depth S O W) (scaled S O W):=by
  intro i
  have M:=(mem_erase.mp i.property).2
  obtain ⟨m,n,_,E⟩:=pairLines H N M
  obtain ⟨a,b,J⟩:=F.expand _ (ev_form i.val m)
  obtain ⟨d,e,L⟩:=F.expand _ (ev_form i.val n)
  have ni:=nz i.val i.property
  refine ⟨-TangentProof.norm S O*(TangentProof.norm S i.val)⁻¹/(W i.val^2),
    a,b,ev i.val m O,d,e,ev i.val n O,?_,?_,?_,?_⟩
  · have V:=pairSkew large H N M A
    rw [E O,U i.val] at V
    have R:=TangentProof.norm_ne S O
    unfold axis
    field_simp
    field_simp at V
    linear_combination -V
  · have V:=J i.val
    rw [ev_zero] at V
    unfold axis depth
    field_simp
    linear_combination -V
  · have V:=L i.val
    rw [ev_zero] at V
    unfold axis depth
    field_simp
    linear_combination -V
  intro j
  have nj:=nz j.val j.property
  unfold scaled axis depth
  rw [E j.val,J j.val,L j.val]
  field_simp

end
end Torus.ArcGap
