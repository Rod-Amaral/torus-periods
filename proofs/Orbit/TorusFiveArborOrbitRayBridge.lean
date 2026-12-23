import TorusFiveArborOrbitRayBiform
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "Pt" => XY p
variable {F G W X₀:XY p→ZMod p} {O j₀ u v:XY p} {S:Finset (XY p)} {k h m:ℕ}
open ArcGap TangentProof Interp
variable {I:Type} [Fintype I] {U:I→XY p} {T:Tangents S d}
variable {f g:ℕ→(ZMod p)[X]} {A B:(ZMod p)[X]}

theorem Determines.biform (H:Determines S (2*d)) (T:Tangents S d) (D:0<d):
    Nonempty (Biform T):=by
  obtain ⟨r,J,R⟩:=H.weights (show d≤2*d by omega)
  let e:=(-1:K)^(d+1)
  let B (x y:Pt):=∑i:↥S,r i x*T.value i y
  have E (x:Pt):Shape d (B x):=by
    exact Shape.sum (U:=univ) (f:=fun i:↥S=>fun y=>r i x*T.value i y)
      (fun i _=>(row_degree T i.property).scale _)
  have V (y:Pt):Shape d (fun x=>B x y):=by
    unfold B
    simp_rw [mul_comm _ (T.value _ y)]
    exact Shape.sum (U:=univ) (f:=fun i:↥S=>fun x=>T.value i y*r i x)
      (fun i _=>(J i).scale _)
  have A (x y:Pt) (Y:y∈S):B x y=e*T.value y x:=by
    unfold B
    rw [R _ (row_degree T Y) x,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [row_swap T D i.property Y,mul_left_comm]
  have C (x:Pt) (X₁:x∈S):B x=T.value x:=by
    apply H.ext (E x) (row_degree T X₁) (by omega)
    exact fun y Y=>(A _ _ Y).trans (row_swap T D X₁ Y).symm
  refine ⟨⟨B,C,?_,?_⟩⟩
  · intro x y
    have Q:B x=fun y=>e*B y x:=by
      apply H.ext (E x) ((V x).scale e) (by omega)
      intro u U
      exact (A x u U).trans (by rw [C _ U])
    exact congrFun Q y
  intro x y t
  have Q:Shape (2*d) (fun u=>B u (link u y t)):=by
    rw [two_mul]
    exact Shape.sum (U:=univ) (f:=fun i:↥S=>fun u=>r i u*T.value i (link u y t))
      (fun i _=>(J i).mul (linked_degree T i.property y t))
  have L:(fun u=>B u (link u y t))=fun u=>t^d*B u y:=by
    apply H.ext Q (((V y).scale _).mono (by omega)) le_rfl
    intro i I
    rw [C _ I,row_mul T I]
  exact congrFun L x

end
end Torus.OrbitRay
