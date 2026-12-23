import TorusFiveArborFillPin
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


open scoped Nat

theorem Joint.interpolate (hm:0<m) (A:Joint m f V) :
    ∃u:ℤ→ℤ,Local m u ∧ pick m u f V=V:=by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    by_cases h:m=1
    · subst m
      exact ⟨fun _=>0,Rigid.constant _ _,filter_true_of_mem fun _ _=>by
        simp [Int.modEq_iff_dvd]⟩
    obtain ⟨p,hp,dvd⟩:=Nat.exists_prime_and_dvd h
    let r:=ordCompl[p] m
    let a:=m.factorization p
    have eq:r*p^a=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m p)
    have co:r.Coprime (p^a):=(Nat.coprime_ordCompl hp hm.ne').symm.pow_right a
    have small:r<m:=by
      refine lt_of_le_of_ne (Nat.ordCompl_le m p) ?_
      intro he
      have h:p∣r:=by rw [he];exact dvd
      exact Nat.not_dvd_ordCompl hp hm.ne' h
    have hr:0<r:=Nat.ordCompl_pos p hm.ne'
    have rd:r∣m:=Nat.ordCompl_dvd m p
    have pd:p^a∣m:=Nat.ordProj_dvd m p
    obtain ⟨u,U,T⟩:=ih r small hr (A.restrict rd)
    obtain ⟨v,B,C⟩:=(A.restrict pd).choose hp
    obtain ⟨w,W,J⟩:=Rigid.merge (f:=f) (V:=V) co U B
    rw [eq,T,C] at J
    exact ⟨w,by rwa [eq] at W,J⟩

theorem interpolate (hm:0<m) :
    Joint m f V ↔ ∃u:ℤ→ℤ,Local m u ∧ pick m u f V=V:=by
  refine ⟨Joint.interpolate hm,?_⟩
  rintro ⟨u,U,J⟩
  rw [←J]
  exact joint_pick U

def Safe (m k d:ℕ) :=
  ∀(α:Type) (f:α→Point) (V:Finset α),Abundant m k d f V →
    ∀u:ℤ→ℤ,Local m u → (pick m u f V).card≤k

theorem Works.safe (hm:0<m) (A:Works m k d) : Safe m k d:=fun _ _ _ H _=>A.non_linear hm H

theorem Safe.clique (hm:0<m) (A:Safe m k d) (H:Abundant m k d f V)
    {S:Finset ι} (L:S⊆V) (B:Joint m f S) : S.card≤k:=by
  obtain ⟨u,U,T⟩:=B.interpolate hm
  have K:pick m u f S⊆pick m u f V:=filter_subset_filter _ L
  rw [T] at K
  exact (card_le_card K).trans (A _ _ _ H u U)

theorem Safe.lower (A:Safe m k d) (D:b≤d) : Safe m k b:=
  fun _ _ _ H=>A _ _ _ ⟨H.1,H.2.trans (Nat.add_le_add_left D _)⟩

end Torus.Projection.Energy.Fill
