import TorusFiveStable

/-! No final direction can already be occupied by another row. -/
namespace Torus.Five.Profile.Stable
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {G H : Band T 0} (P : Stable G) (Q : Stable H) {i j : K}

include P Q in
theorem apart (ht : Valid T) (diff : (H.t:K) ≠ G.t) (same : H.a=G.a)
    (i j : K) : H.A j ≠ G.A i := by
  intro eq
  apply P.reject ht i ((Q.B j-P.B i)/((H.t:K)-G.t))
  intro k
  let u := ((H.idx j 0).val:ℤ)-(G.idx i k).val
  have e : (u:K) = (H.t:K)-G.t := by
    unfold u
    rw [H.loc,G.loc]
    simp [show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := e.symm ▸ sub_ne_zero.mpr diff
  have out : ¬ (25:ℤ) ∣ u := by
    rintro ⟨q,hq⟩
    exact un (by rw [hq];simp [show (25:K) = 0 by decide])
  let v := rep (Q.B j)-rep (P.B i)+5*(rep (Q.C j)-rep (P.C i))+25*(Q.D j 0-P.D i k)
  apply cover (d:=3) (j:=0) (v:=v) out (by simp [u]) _ un
  · rw [e,div_mul_cancel₀ _ (sub_ne_zero.mpr diff)]
    simp [v,show (5:K) = 0 by decide,show (25:K) = 0 by decide]
  rw [G.code,H.code,same,P.eq,Q.eq,eq]
  unfold v
  ring

theorem different (ht : Valid T) (ji : j ≠ i) (h : G.A j=G.A i) : P.B j ≠ P.B i := by
  intro eq
  apply P.reject ht i ((P.C j-P.C i)/(j-i))
  intro k
  let u := rep j-rep i+5*(rep 0-rep k)
  have ue : (u:K) = j-i := by simp [u,show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := by rw [ue];exact sub_ne_zero.mpr ji
  have dx : ((G.idx j 0).val:ℤ)-(G.idx i k).val = (5:ℤ)^1*u := by
    rw [G.loc,G.loc]
    unfold u
    ring
  let v := rep (P.C j)-rep (P.C i)+5*(P.D j 0-P.D i k)
  apply cover (d:=3) (j:=1) _ dx (v:=v) _ un
  · rw [ue,div_mul_cancel₀ _ (sub_ne_zero.mpr ji)]
    simp [v,show (5:K) = 0 by decide]
  · rw [dx]
    rintro ⟨r,hr⟩
    exact un ((ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mpr ⟨r,by norm_num at hr;omega⟩)
  rw [G.code,G.code,P.eq,P.eq,h,eq]
  unfold v
  ring

#print axioms apart
#print axioms different
end Torus.Five.Profile.Stable
