import TorusFiveArborTritSlope
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

theorem alternatives : ∀u v w c:F,c≠0 →
    0-c*u=1-c*v ∨ 0-c*u=2-c*w ∨ 1-c*v=2-c*w ∨
    (0+c*u=1+c*v ∧ 0+c*u=2+c*w) ∨ (u=v ∧ u=w):=by decide +kernel

theorem Board.split_of_not (h:Board b U f w) (Z:z∈rich U w 3)
    (D:¬Solid U f w) (C:c≠0):Split U f w z c:=by
  obtain ⟨i,A,a⟩:=h.spans Z 0
  obtain ⟨j,B,g⟩:=h.spans Z 1
  obtain ⟨l,H,r⟩:=h.spans Z 2
  have ij:i≠j:=fun e=>(by decide:(0:F)≠1) (a.symm.trans ((congrArg (col f) e).trans g))
  have il:i≠l:=fun e=>(by decide:(0:F)≠2) (a.symm.trans ((congrArg (col f) e).trans r))
  have jl:j≠l:=fun e=>(by decide:(1:F)≠2) (g.symm.trans ((congrArg (col f) e).trans r))
  rcases alternatives (top f i) (top f j) (top f l) c C with E|E|E|⟨E,W⟩|⟨E,W⟩
  · exact ⟨i,A,j,B,ij,by simpa only [slope,a,g] using E⟩
  · exact ⟨i,A,l,H,il,by simpa only [slope,a,r] using E⟩
  · exact ⟨j,B,l,H,jl,by simpa only [slope,g,r] using E⟩
  · exfalso
    apply h.safe i (mem_fibre.mp A).1 j (mem_fibre.mp B).1 l (mem_fibre.mp H).1 ij il jl
      ((mem_fibre.mp A).2.trans (mem_fibre.mp B).2.symm)
    apply slanted (c:= -c)
    · simpa only [slope,a,g,neg_mul,sub_neg_eq_add] using E
    simpa only [slope,a,r,neg_mul,sub_neg_eq_add] using W
  exfalso
  apply D
  apply h.solid Z (r:=top f i)
  intro k K
  rcases (show ∀x:F,x=0 ∨ x=1 ∨ x=2 by decide) (col f k) with P|P|P
  · rw [h.inj z K A (P.trans a.symm)]
  · rw [h.inj z K B (P.trans g.symm),E]
  rw [h.inj z K H (P.trans r.symm),W]
end Torus.Near.Trit
