import TorusFiveArborFillChoice
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}

namespace Triangle
open Polynomial
noncomputable section
variable [Fact p.Prime] {h:ℕ} {S:Finset (ZMod p)} {z:ZMod p}
local notation "F" => ZMod p


def keep (S:Finset F) (h:ℕ) : Finset (F×F) :=
  (S ×ˢ nz p).filter fun z=>z.1≠z.2^h

theorem mem {x y:F} : (y,x)∈keep S h ↔ y∈S ∧ x≠0 ∧ y≠x^h :=by
  simp [keep,nz,and_assoc]

theorem Choice.sign (D:Choice h S) (H:p=2*h+1) (Z:z≠0):z^h∈S:=
  (signs H Z).elim (fun G=>G.symm ▸ D.2.1) (fun G=>G.symm ▸ D.2.2.1)

theorem Choice.skip (D:Choice h S) (H:p=2*h+1) (t c:F) :
    ∃y∈S,(y,t*y+c)∉keep S h:=by
  by_contra! L
  have K (y:F) (Y:y∈S): t*y+c≠0 ∧ y≠(t*y+c)^h := (mem.mp (L y Y)).2
  obtain ⟨A,B⟩:=K 1 D.2.1
  obtain ⟨_,C⟩:=K (-1) D.2.2.1
  have T:(t*1+c)^h=(t*(-1)+c)^h:=by
    by_cases M:t=0
    · simp [M]
    let z:=-c/t
    have I:z*t= -c:=div_mul_cancel₀ _ M
    have Z:z∉S:=fun J=>(K _ J).1 (by rw [mul_comm,I,neg_add_cancel])
    rw [show t*1+c= -t*(z-1) by linear_combination I,
        show t*(-1)+c= -t*(z+1) by linear_combination I,mul_pow,mul_pow,D.2.2.2 z Z]
  exact C (T.symm.trans ((signs H A).resolve_left B.symm)).symm

theorem Choice.count (D:Choice h S) (H:p=2*h+1) :
    (keep S h).card+(h+1)=p*(h+1):=by
  let V:=S ×ˢ nz p
  let g:=fun x:F=>(x^h,x)
  have J:(V.filter fun v=>v.1=v.2^h)=(nz p).image g:=by
    ext v
    rcases v with ⟨y,x⟩
    constructor
    · intro M
      obtain ⟨I,Q⟩:=mem_filter.mp M
      exact mem_image.mpr ⟨x,(mem_product.mp I).2,Prod.ext Q.symm rfl⟩
    intro M
    obtain ⟨u,U,T⟩:=mem_image.mp M
    rw [←T]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨D.sign H (mem_erase.mp U).1,U⟩,rfl⟩
  have K:=card_filter_add_card_filter_not (s:=V) (fun v=>v.1=v.2^h)
  rw [J,card_image_of_injective _ (fun _ _ T=>congrArg Prod.snd T),nz_card,
    show V.card=(h+2)*(p-1) by rw [show V=S ×ˢ nz p from rfl,card_product,D.1,nz_card]] at K
  change p-1+(keep S h).card=_ at K
  rw [show p-1=2*h by omega] at K
  nlinarith

end
end Triangle

end Torus.Projection.Energy.Fill
