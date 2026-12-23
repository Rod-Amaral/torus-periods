import TorusFiveArborOrbitRayViewpoint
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

theorem Viewpoint.graph (P:Viewpoint S O W X₀) (A:Arc S) (T:Tangents S d)
    (D:0<d) [Nonempty I] (L:∀i,U i∈S.erase O) (J:Function.Injective U):
    Nonempty (TangentGraph d (fun i=>(coord W X₀ (U i)).1)
      (fun i=>(coord W X₀ (U i)).2)):=by
  let t (i:I):=(coord W X₀ (U i)).1
  let z (i:I):=(coord W X₀ (U i)).2
  obtain ⟨Q,B,Q₁⟩:=P.principal T
  have E (i:I):U i∈S:=(mem_erase.mp (L i)).2
  have Q₂:Q≠0:=by
    obtain ⟨i⟩:=‹Nonempty I›
    intro W₁
    have Q₃:=Q₁ _ (L i)
    rw [W₁,eval_zero] at Q₃
    exact (div_ne_zero (T.nz _ (E i) _ P.mem (mem_erase.mp (L i)).1)
      (pow_ne_zero d (P.hz _ (L i)))) Q₃
  choose a H using fun i k=>P.restrict (T.form _ (E i) k) (L i) (T.van _ (E i) k)
  let b (i:I) (k:Fin d):=T.lines (U i) k O
  let r (i:I):=T.scale (U i)/(W (U i))^d
  obtain ⟨h,R⟩:=table_row D a b r t z
  have main (i j:I):T.value (U i) (U j)/((W (U i))^d*(W (U j))^d)=
      Q.eval (t i)*(z j-z i)^d+(t j-t i)*row t z h i j:=by
    have G:r i*(∏k,b i k)=Q.eval (t i):=by
      rw [show t i=(coord W X₀ (U i)).1 from rfl,←Q₁ _ (L i)]
      unfold r b Tangents.value
      ring
    rw [←G,←R]
    have K₁ (k:Fin d):T.lines (U i) k (U j)/W (U j)=
        tilted (a i k) (b i k) (t i) (z i) (t j,z j):=H i k _ (L j)
    simp_rw [←K₁,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
    unfold r Tangents.value
    ring
  let e:=(-1:K)^(d+1)
  refine ⟨⟨fun i j C₁=>J (P.frame.inject A P.mem P.hz (L i) (L j) C₁),Q,B,Q₂,e,h,?_⟩⟩
  intro i j
  change (Q.eval (t i)+Q.eval (t j))*(z j-z i)^d=(t i-t j)*(row t z h i j+e*row t z h j i)
  by_cases C₁:i=j
  · subst j
    rw [sub_self,zero_pow D.ne',mul_zero,sub_self,zero_mul]
  have V:T.value (U i) (U j)=e*T.value (U j) (U i):=T.sym _ (E i) _ (E j) (J.ne C₁)
  have G:=main i j
  rw [V,mul_div_assoc,mul_comm ((W (U i))^d),main j i] at G
  have M:e*(z i-z j)^d= -((z j-z i)^d):=by
    unfold e
    rw [pow_succ',mul_assoc,←mul_pow]
    simp
  linear_combination -G + Q.eval (t j)*M

end
end Torus.OrbitRay
