import TorusFiveArborOrbitRayLaw

namespace Torus.OrbitRay
open Finset TangentProof
open scoped Classical
noncomputable section

variable {p q m n k N c : ℕ} {I:Type} {f:I→Point} {U:Finset I} {i j l:I} {g:Point→Point→ℕ}

def position (m n:ℕ) (x:Point):ZMod m × ZMod n:=(x.1,x.2)

def charge (m n h:ℕ) (x y:Point) :=
  1 + if position m n x=position m n y then h-2 else 0

theorem identical {x y:Point} (e:position m n x=position m n y) (z:Point) :
    Line m n x y z:=by
  obtain ⟨e₁,e₂⟩:=Prod.mk.inj e
  refine ⟨0,1,z.1-x.1,z.2-x.2,?_,?_,?_,?_⟩
  · rw [←ZMod.intCast_eq_intCast_iff,Int.cast_sub,e₁]
    simp
  · rw [←ZMod.intCast_eq_intCast_iff,Int.cast_sub,e₂]
    simp
  · simp
  · simp

theorem OnGrid.singleton (hu:OnGrid m n U f) (hi:i∈U) (hj:j∈U.erase i)
    (e:position m n (f i)=position m n (f j)):
    U.erase i={j}:=by
  ext l
  rw [mem_singleton]
  constructor
  · intro hl
    obtain ⟨ji,hj⟩:=mem_erase.mp hj
    obtain ⟨li,hl⟩:=mem_erase.mp hl
    exact by_contra fun lj=>hu i hi j hj l hl ji.symm li.symm (Ne.symm lj) (identical e _)
  · rintro rfl
    exact hj

theorem charge_law (hm:0<m) (hb:tau m n≤k):Law m n (k-1) (charge m n k):=by
  intro I U f hu i hi
  have two:=le_trans (Near.Trit.two_any hm) hb
  by_cases h:∃j∈U.erase i,position m n (f i)=position m n (f j)
  · obtain ⟨j,hj,e⟩:=h
    rw [hu.singleton hi hj e,sum_singleton]
    simp only [charge,e,ite_true]
    omega
  push Not at h
  have h₁ (j) (hj:j∈U.erase i):charge m n k (f i) (f j)=1:=by simp [charge,h _ hj]
  rw [sum_congr rfl h₁,sum_const,card_erase_of_mem hi,smul_eq_mul,mul_one]
  exact Nat.sub_le_sub_right ((hu.card_le hm).trans hb) _

theorem Law.smaller {a:Point→Point→ℕ} (H:Law m n c g) (hs:∀ x y,a x y≤g x y):
    Law m n c a:=by
  intro I U f hu i hi
  exact le_trans (sum_le_sum fun _ _=>hs _ _) (H U f hu i hi)

theorem Law.extend [Fact p.Prime] (H:Law m n c g) (co:Nat.Coprime (m*n) (p*p)):
    Law (m*p) (n*p) ((p+1)*c) g:=by
  apply Law.smaller (H.lift co)
  intro x y
  simp only [weigh]
  split <;> simp [add_mul]

end
end Torus.OrbitRay
