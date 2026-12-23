import TorusFiveArborOrbitRayComplete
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

def Determines (S:Finset (XY p)) (n:ℕ):Prop:=
  ∀F:Pt→K,Shape n F→(∀x∈S,F x=0)→F=0

theorem Determines.ext (H:Determines S n) (U:Shape m F) (V:Shape m G) (L:m≤n)
    (Q:∀x∈S,F x=G x):F=G:=by
  apply sub_eq_zero.mp
  exact H _ ((U.sub V).mono L) (fun x X₁=>sub_eq_zero.mpr (Q _ X₁))

def space (p n:ℕ) [Fact p.Prime]:Submodule (ZMod p) (XY p→ZMod p) where
  carrier:={f|Shape n f}
  add_mem':=fun F G=>Shape.add F G
  zero_mem':=Shape.low n 0
  smul_mem':=fun r {_} F=>Shape.scale F r

theorem units {J:Type} [Fintype J] [DecidableEq J] (f:J→K):
    ∑i,f i • (Pi.single i (1:K):J→K)=f:=by
  ext i
  simp [Pi.single_apply]

theorem Determines.weights (H:Determines S n) (D:d≤n):
    ∃r:↥S→Pt→K,(∀i,Shape d (r i)) ∧ ∀F:Pt→K,Shape d F→∀x,F x=∑i,r i x*F i:=by
  let V:=space p d
  let z:V→ₗ[K](↥S→K):={
    toFun:=fun f i=>f.val i
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl}
  have J:Function.Injective z:=by
    intro f g E
    apply Subtype.ext
    apply H.ext (F:=f.val) (G:=g.val) (m:=d) f.property g.property D
    exact fun x X₁=>congrFun E ⟨x,X₁⟩
  obtain ⟨g,G⟩:=z.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr J)
  refine ⟨fun i=>(g (Pi.single i 1)).val,fun i=>(g (Pi.single i 1)).property,?_⟩
  intro F F₁ x
  let f:V:=⟨F,F₁⟩
  have E:g (z f)=f:=congrArg (fun T:V→ₗ[K]V=>T f) G
  rw [←units (z f),map_sum] at E
  have Y:=congrArg (fun y:V=>y.val x) E.symm
  simp only [map_smul,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul] at Y
  simp_rw [mul_comm _ (F _)]
  exact Y

end
end Torus.OrbitRay
