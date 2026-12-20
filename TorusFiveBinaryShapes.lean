import TorusFiveBinaryBasis

/-! No 16-point set is possible at height 14. -/
namespace Torus.BinaryCases.Seven
variable {f : F}

namespace Basis
variable (B : Basis f) {R S : XY 2}

def Holds (R : XY 2) (T : List P) := ∀ x ∈ T, ∃ i ∈ cell f R, B.norm i = x

theorem realize (ne : R ≠ O) : ∃ U ∈ shapes, B.Holds R U := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,ac,ad,bc,bd,cd⟩ := four B.cap R
  obtain ⟨U,hU,sub⟩ := included
    (B.allowable ne ha) (B.allowable ne hb) (B.allowable ne hc) (B.allowable ne hd)
    (B.compatible ne ha hb ab) (B.compatible ne ha hc ac) (B.compatible ne ha hd ad)
    (B.compatible ne hb hc bc) (B.compatible ne hb hd bd) (B.compatible ne hc hd cd)
    (B.normalized ne ne ha hb hc ab ac bc) (B.normalized ne ne ha hb hd ab ad bd)
    (B.normalized ne ne ha hc hd ac ad cd) (B.normalized ne ne hb hc hd bc bd cd)
  refine ⟨U,hU,?_⟩
  intro x hx
  rcases sub x hx with rfl|rfl|rfl|rfl
  · exact ⟨a,ha,rfl⟩
  · exact ⟨b,hb,rfl⟩
  · exact ⟨c,hc,rfl⟩
  exact ⟨d,hd,rfl⟩

theorem fits_of {U V : List P} (hu : B.Holds R U) (hv : B.Holds S V)
    (ne : R ≠ O) (ne' : S ≠ O) (rs : R ≠ S) : fits U V := by
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  by_cases e : x = y
  · simp [e]
  simp only [decide_eq_false e, Bool.false_or]
  apply List.all_eq_true.mpr
  intro z hz
  obtain ⟨i,hi,rfl⟩ := hu x hx
  obtain ⟨j,hj,rfl⟩ := hu y hy
  obtain ⟨k,hk,rfl⟩ := hv z hz
  exact decide_eq_true (B.normalized ne ne' hi hj hk (fun eq => e (congrArg B.norm eq))
    (distinct rs hi hk) (distinct rs hj hk))

end Basis

theorem no_cap : ¬ HasCap 14 14 16 := by
  rintro ⟨f,h⟩
  obtain ⟨B⟩ := basis_exists h
  obtain ⟨U,hU,hu⟩ := B.realize (R:=(0,1)) (by decide)
  obtain ⟨V,hV,hv⟩ := B.realize (R:=(1,0)) (by decide)
  obtain ⟨W,hW,hw⟩ := B.realize (R:=(1,1)) (by decide)
  exact impossible hU hV hW
    (B.fits_of hu hv (by decide) (by decide) (by decide))
    (B.fits_of hv hu (by decide) (by decide) (by decide))
    (B.fits_of hu hw (by decide) (by decide) (by decide))
    (B.fits_of hw hu (by decide) (by decide) (by decide))
    (B.fits_of hv hw (by decide) (by decide) (by decide))
    (B.fits_of hw hv (by decide) (by decide) (by decide))

#print axioms no_cap
end Torus.BinaryCases.Seven
