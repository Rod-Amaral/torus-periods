import TorusFiveArborRealSupply
import TorusFiveArborPoolActual
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}

open Torus.Compression.Pivot.Majority.Rays.Fan
open Offset Offset.Pool Offset.Pool.Full Offset.Pool.Full.Threshold
variable {i j : ι} {g:ι→Point}

open Torus.Compression.SectionLine.Lift Offset.Pool.Full.Threshold.Example
variable {Z : ℕ→ℤ}

def step (p:ℕ) (y:ℤ):ℤ:=if (p:ℤ)∣y then 0 else 1

theorem step_local (hp:p.Prime) (a:ℕ):Local (p^a) (step p):=by
  intro d D x y E
  obtain ⟨j,_,rfl⟩:=(Nat.dvd_prime_pow hp).mp D
  by_cases Q:j=0
  · simp [Q,Int.modEq_iff_dvd]
  rw [Nat.cast_pow] at E
  simp only [step,(E.of_dvd (dvd_pow_self _ Q)).dvd_iff,Int.ModEq.refl]

theorem selected (hp:p.Prime) (ha:0<a) (hh:0<h) (D:0<r) (Z:ℕ→ℤ) :
    2<(pick (p^a) (step p) (fun i:grid p a h r=>high p a Z i.val.1 i.val.2)
            univ).card :=by
  let _:Fact p.Prime:=⟨hp⟩
  let x:grid p a h r:=⟨(0,0),mem_grid.mpr (.inr (.inl ⟨rfl,mem_insert_self _ _⟩))⟩
  let y:grid p a h r:=⟨(p^h,0),mem_grid.mpr (.inl ⟨rfl,rfl⟩)⟩
  have P:(p:ℤ)∣(p:ℤ)^a:=dvd_pow_self _ ha.ne'
  have Q:(p:ℤ)∣(p:ℤ)^h:=dvd_pow_self _ hh.ne'
  have pos:=pow_pos hp.pos h
  have R:¬(p:ℤ)∣1:=(Nat.prime_iff_prime_int.mp hp).not_dvd_one
  let z:grid p a h r:=⟨(1,1),mem_grid.mpr (.inr (.inr ⟨rfl,mem_filter.mpr
    ⟨mem_range.mpr (big ha),fun K=>hp.not_dvd_one ((dvd_pow_self p D.ne').trans K)⟩⟩))⟩
  have G:(p:ℤ)∣(p:ℤ)^a*(p*Z 0):=dvd_mul_of_dvd_left P _
  have K:(p:ℤ)∣(p:ℤ)^a*(p*Z 1):=dvd_mul_of_dvd_left P _
  have L:¬(p:ℤ)∣1+(p:ℤ)^a*(p*Z 1):=fun T=>R ((dvd_add_left K).mp T)
  refine two_lt_card_iff.mpr ⟨x,y,z,?_,?_,?_,?_,?_,?_⟩
  · simp [x,pick,high,step,G]
  · simp [y,pick,high,step,dvd_add Q G]
  · simp [z,pick,high,step,L]
  · exact fun E=>pos.ne (congrArg (fun u=>(u:ℕ×ℕ).1) (congrArg Subtype.val E))
  · exact fun E=>zero_ne_one (congrArg (fun u=>(u:ℕ×ℕ).2) (congrArg Subtype.val E))
  exact fun E=>zero_ne_one (congrArg (fun u=>(u:ℕ×ℕ).2) (congrArg Subtype.val E))

end Genuine

end Torus.Projection.Energy.Fill
