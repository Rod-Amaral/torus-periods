import TorusFiveArborTritBoard
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

def slope (f:I→Point) (c:F) (i:I):F:=col f i-c*top f i

theorem slanted (E:slope f c i=slope f c j) (G:slope f c i=slope f c l) :
    Line 3 (3^(b+1)) (f i) (f j) (f l):=by
  let V:Finset I:={i,j,l}
  have T:=tilt (b:=3^(b+1)) f V 1 (by simp [Int.ModEq]) c (slope f c i)
  apply T i _ j _ l _ <;> apply mem_part.mpr <;> refine ⟨by simp [V],?_⟩ <;>
    simp only [Int.ediv_one]
  · rfl
  · exact E.symm
  exact G.symm

def Solid (U:Finset I) (f:I→Point) (w:I→Fin t) :=
  ∀i∈U,∀j∈U,w i=w j → top f i=top f j

def Split (U:Finset I) (f:I→Point) (w:I→Fin t) (z:Fin t) (c:F):=
  ∃i∈fibre U w z, ∃j∈fibre U w z,i≠j ∧ slope f c i=slope f c j

theorem Board.block (h:Board b U f w) (I₁:i∈fibre U w z) (J:j∈fibre U w z)
    (ij:i≠j) (E:slope f c i=slope f c j)
    (L:l∈U) (G:w l≠z) : slope f c i≠slope f c l := by
  obtain ⟨A,B⟩:=mem_fibre.mp I₁
  obtain ⟨C,D⟩:=mem_fibre.mp J
  exact fun H=>h.safe i A j C l L ij (fun R=>G (R ▸ B)) (fun R=>G (R ▸ D))
    (B.trans D.symm) (slanted E H)

theorem Board.solid (h:Board b U f w) (Z:z∈rich U w 3)
    {r:F} (T:∀i∈fibre U w z,top f i=r) : Solid U f w := by
  intro i I₁ j J E
  by_contra D
  have K:w i≠z:=by
    intro N
    exact D ((T i (mem_fibre.mpr ⟨I₁,N⟩)).trans
      (T j (mem_fibre.mpr ⟨J,E.symm.trans N⟩)).symm)
  let c:=(col f i-col f j)/(top f i-top f j)
  have L:slope f c i=slope f c j:=by
    have H:c*(top f i-top f j)=col f i-col f j:=div_mul_cancel₀ _ (sub_ne_zero.mpr D)
    unfold slope
    linear_combination -H
  obtain ⟨l,M,G⟩:=h.spans Z (slope f c i+c*r)
  apply h.block (mem_fibre.mpr ⟨I₁,rfl⟩) (mem_fibre.mpr ⟨J,E.symm⟩)
    (fun Y=>D (by rw [Y])) L (mem_fibre.mp M).1
    (by rw [(mem_fibre.mp M).2];exact K.symm)
  change slope f c i=col f l-c*top f l
  rw [G,T l M,add_sub_cancel_right]
end Torus.Near.Trit
